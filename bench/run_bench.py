#!/usr/bin/env python3
"""o3 benchmark harness.

Builds every benchmark in bench/o3 (native, via the o3 binary), bench/rust
(rustc -O) and runs bench/python with the current interpreter. Each program
prints a single checksum line; the harness verifies that all
implementations agree, that o3 interp/vm agree with o3 native, times each
implementation (median of --reps runs after --warmup), and writes
bench/RESULTS.md. A failure in one implementation is recorded, never fatal
to the whole run.

Usage (from the repository root):
    python bench/run_bench.py [--reps N] [--warmup N] [--only a,b]
                               [--backend-timeout SECS] [--skip-o3]
                               [--generate-corpus-only]
"""
import argparse
import math
import os
import platform
import random
import shutil
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "bench"
BIN = BENCH / "bin"
CORPUS = BENCH / "text_corpus.txt"
EXE = ".exe" if os.name == "nt" else ""

BENCHMARKS = [
    "numeric_sum",
    "party_power",
    "fib",
    "word_count",
    "histogram",
    "matmul_small",
    "text_ops",
]

VOCAB = (
    "arena blade comet delta ember falcon garnet harbor island jungle "
    "karma lagoon marble nectar onyx pebble quartz raven sable tundra "
    "umbra violet willow xenon yarn zephyr anchor beacon cinder dagger "
    "eagle fjord glacier hammer ivory jasper kettle lantern meadow "
    "nomad ocean palace quiver ridge saddle timber velvet walnut "
    "yonder zenith atlas birch cobra dune elm flint grove heron iris "
    "jade kestrel larch maple nutmeg opal pine quill rowan sorrel "
    "thorn ursula verbena wren yarrow zinnia amber basalt cedar "
    "dahlia elder fern garnet hazel indigo juniper kelp linden "
    "magnolia nut oak poppy rue sorrel tansy ulmus vervain wisteria "
    "yucca zelkova acacia beech clover dogwood elmwood fjordia"
).split()

CORPUS_WORDS = 2_000_000


def ensure_corpus():
    """Generate bench/text_corpus.txt (~13 MB, 2M seeded words) if missing/small.

    An existing file under 10 MB is treated as a stale smaller corpus
    (the previous generation was 320k words / ~2 MB) and regenerated.
    Generation is deterministic: random.Random(42).choice over VOCAB,
    so the first N words are a prefix of any larger generation.
    """
    if CORPUS.exists() and CORPUS.stat().st_size >= 10_000_000:
        return f"{CORPUS.stat().st_size} bytes (existing)"
    rng = random.Random(42)
    words = [rng.choice(VOCAB) for _ in range(CORPUS_WORDS)]
    text = " ".join(words)
    CORPUS.write_text(text, encoding="utf-8")
    return f"{len(text.encode())} bytes (generated, seed 42)"


def find_o3():
    env = os.environ.get("O3_BIN")
    if env:
        return env
    cands = []
    for base in ("target", "target-vm", "target-frontend", "target-native"):
        # Release first: a stale debug build must not shadow the freshly
        # built release binary (O3_BIN still overrides everything).
        for prof in ("release", "debug"):
            cands.append(ROOT / base / prof / ("o3" + EXE))
            cands.append(ROOT / base / prof / "o3")
    cands.append(ROOT / ("o3" + EXE))
    for c in cands:
        if c.exists():
            return str(c)
    which = shutil.which("o3")
    if which:
        return which
    # Fall back to building at the repo root.
    cargo = shutil.which("cargo")
    if cargo:
        try:
            subprocess.run([cargo, "build"], cwd=ROOT, timeout=900,
                           capture_output=True, text=True)
            built = ROOT / "target" / "debug" / ("o3" + EXE)
            if built.exists():
                return str(built)
        except Exception:
            pass
    return None


def run_once(cmd, timeout):
    """Returns (ok, stdout_stripped, elapsed_ms, error_excerpt)."""
    t0 = time.perf_counter()
    try:
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, "", (time.perf_counter() - t0) * 1000, f"timeout after {timeout}s"
    except Exception as e:  # spawn failure etc.
        return False, "", (time.perf_counter() - t0) * 1000, str(e)
    ms = (time.perf_counter() - t0) * 1000
    err = (p.stderr or "").strip()
    if p.returncode != 0:
        return False, p.stdout.strip(), ms, (err or p.stdout).strip()[:600]
    return True, p.stdout.strip(), ms, err[:300]


def time_impl(cmd, reps, warmup, timeout):
    """Warmup + reps timed runs.

    Returns dict with median_ms, min_ms (reported alongside the median so
    startup/scheduling noise is visible, not hidden), stdout, error.
    """
    res = {"ok": False, "median_ms": None, "min_ms": None, "stdout": None, "error": ""}
    outputs = []
    for _ in range(warmup):
        ok, out, _ms, err = run_once(cmd, timeout)
        if not ok:
            res["error"] = err
            return res
        outputs.append(out)
    times = []
    for _ in range(reps):
        ok, out, ms, err = run_once(cmd, timeout)
        if not ok:
            res["error"] = err
            if outputs:
                res["stdout"] = outputs[0]
            return res
        outputs.append(out)
        times.append(ms)
    if len(set(outputs)) != 1:
        res["error"] = f"nondeterministic stdout across runs: {sorted(set(outputs))[:3]}"
        return res
    res["ok"] = True
    res["stdout"] = outputs[0]
    res["median_ms"] = statistics.median(times) if times else None
    res["min_ms"] = min(times) if times else None
    return res


def fence(s):
    return "```\n" + (s or "").replace("```", "`` `")[:800] + "\n```"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--warmup", type=int, default=1)
    ap.add_argument("--only", default=None, help="comma-separated benchmark names")
    ap.add_argument("--backend-timeout", type=int, default=120)
    ap.add_argument("--timeout", type=int, default=300, help="per timed run, seconds")
    ap.add_argument("--skip-o3", action="store_true", help="skip o3 entirely")
    ap.add_argument("--generate-corpus-only", action="store_true")
    args = ap.parse_args()

    suite_t0 = time.perf_counter()
    corpus_info = ensure_corpus()
    if args.generate_corpus_only:
        print(f"corpus: {corpus_info}")
        return 0

    names = [n for n in BENCHMARKS
             if not args.only or n in set(args.only.split(","))]
    BIN.mkdir(exist_ok=True)

    rustc = shutil.which("rustc")
    o3 = None if args.skip_o3 else find_o3()

    build_notes = {}
    rust_bin = {}
    if rustc:
        for n in names:
            out = BIN / ("{}_rust{}".format(n, EXE))
            src = BENCH / "rust" / (n + ".rs")
            ok, _o, _ms, err = run_once([rustc, "-O", str(src), "-o", str(out)], 600)
            if ok and out.exists():
                rust_bin[n] = str(out)
            else:
                build_notes[f"rust/{n}"] = f"rustc build failed: {err}"
    else:
        build_notes["rust"] = "rustc not found on PATH"

    o3_bin = {}
    o3_version = ""
    if o3:
        _ok, out, _ms, _err = run_once([o3, "--version"], 30)
        o3_version = out
        for n in names:
            out_path = BIN / ("{}_o3{}".format(n, EXE))
            src = BENCH / "o3" / (n + ".o3")
            ok, _o, _ms, err = run_once(
                [o3, "build", str(src), "-o", str(out_path)], 600)
            if ok and out_path.exists() and out_path.stat().st_size > 0:
                o3_bin[n] = str(out_path)
            else:
                build_notes[f"o3/{n}"] = f"o3 build failed: {err}"
    elif not args.skip_o3:
        build_notes["o3"] = "o3 binary not found (target/, target-*/, PATH; cargo build failed)"

    rows = []
    failures = []  # (benchmark, impl, excerpt); build failures also surface
    # through the per-benchmark impl dicts below, so they are not seeded here.

    speedups = []
    per_bench_ok = True
    startup_note = "not measured"
    wc_medians = {}  # word_count medians, for the pre-hashmap heuristic note

    for n in names:
        impls = {}
        if o3 and n in o3_bin:
            impls["o3"] = time_impl([o3_bin[n]], args.reps, args.warmup, args.timeout)
        elif o3:
            impls["o3"] = {"ok": False, "median_ms": None, "min_ms": None, "stdout": None,
                           "error": build_notes.get(f"o3/{n}", "o3 build failed")}
        if n in rust_bin:
            impls["rust"] = time_impl([rust_bin[n]], args.reps, args.warmup, args.timeout)
        elif rustc:
            impls["rust"] = {"ok": False, "median_ms": None, "min_ms": None, "stdout": None,
                             "error": build_notes.get(f"rust/{n}", "rustc build failed")}
        impls["python"] = time_impl(
            [sys.executable, str(BENCH / "python" / (n + ".py"))],
            args.reps, args.warmup, args.timeout)

        for impl, r in impls.items():
            if not r["ok"]:
                failures.append((n, impl, r["error"] or "failed"))

        outs = {r["stdout"] for r in impls.values() if r["ok"] and r["stdout"] is not None}
        checksums_match = len(outs) == 1 and any(r["ok"] for r in impls.values())
        if outs and len(outs) > 1:
            checksums_match = False
        checksum = next(iter(outs)) if len(outs) == 1 else "-"

        # o3 interp/vm vs native cross-check (once each, full size, guarded).
        backend_status = "not run (no o3 binary)"
        if o3:
            ref = None
            if impls.get("o3", {}).get("stdout") is not None:
                ref = impls["o3"]["stdout"]
            else:
                for r in impls.values():
                    if r["ok"]:
                        ref = r["stdout"]
                        break
            statuses = []
            for backend in ("interp", "vm"):
                ok, out, _ms, err = run_once(
                    [o3, "run", str(BENCH / "o3" / (n + ".o3")),
                     "--backend", backend],
                    args.backend_timeout)
                if not ok:
                    statuses.append(f"{backend}: FAIL ({err[:200]})")
                elif ref is not None and out != ref:
                    statuses.append(f"{backend}: MISMATCH got={out!r} want={ref!r}")
                else:
                    statuses.append(f"{backend}: match")
            backend_status = "; ".join(statuses)

        def med(impl):
            r = impls.get(impl)
            if r and r["ok"] and r["median_ms"] is not None:
                if r.get("min_ms") is not None and args.reps >= 2:
                    return f"{r['median_ms']:.1f} ({r['min_ms']:.1f})"
                return f"{r['median_ms']:.1f}"
            return "FAIL"

        o3_ms = impls.get("o3", {}).get("median_ms") if impls.get("o3", {}).get("ok") else None
        comp = [impls[i]["median_ms"] for i in ("rust", "python")
                if impls.get(i, {}).get("ok") and impls[i]["median_ms"] is not None]
        ratio_txt = "-"
        if o3_ms and comp:
            best = min(comp)
            ratio = best / o3_ms
            speedups.append((n, ratio, o3_ms <= best * 1.02))
            ratio_txt = f"{ratio:.2f}x"
            if o3_ms > best * 1.02:
                per_bench_ok = False
        else:
            per_bench_ok = False
        if not checksums_match:
            per_bench_ok = False

        if n == "word_count":
            wc_medians = {k: v.get("median_ms") for k, v in impls.items() if v.get("ok")}

        rows.append({
            "name": n, "o3": med("o3"), "rust": med("rust"),
            "python": med("python"), "checksum": checksum,
            "match": "yes" if checksums_match else "NO",
            "backends": backend_status, "ratio": ratio_txt,
        })

    # Geomean speedup vs best competitor.
    if speedups and len(speedups) == len(names):
        geo = math.exp(sum(math.log(r) for _, r, _ in speedups) / len(speedups))
    else:
        geo = None
    bar_pass = (geo is not None and geo > 1.0 and per_bench_ok
                and all(ok for _, _, ok in speedups))

    # Startup + native hello size.
    startup_lines = []
    if o3:
        hello = ROOT / "tests" / "conformance" / "01_hello.o3"
        times = []
        ok_all = True
        for _ in range(5):
            ok, out, ms, err = run_once([o3, "run", str(hello)], 120)
            if not ok:
                ok_all = False
                startup_lines.append(f"o3 run hello failed: {err[:300]}")
                break
            times.append(ms)
        if ok_all and times:
            startup_note = (f"`o3 run` 01_hello (vm backend, whole-process "
                            f"wall time): median {statistics.median(times):.1f} ms "
                            f"over {len(times)} runs")
            startup_lines.append(startup_note)
        hello_bin = BIN / ("hello_o3" + EXE)
        ok, _o, _ms, err = run_once([o3, "build", str(hello), "-o", str(hello_bin)], 600)
        if ok and hello_bin.exists():
            size = hello_bin.stat().st_size
            startup_lines.append(
                f"native hello binary size: {size} bytes "
                f"({'< 5 MB PASS' if size < 5_000_000 else '>= 5 MB FAIL'})")
        else:
            startup_lines.append(f"native hello build failed: {err[:300]}")
    startup_note = "\n".join(startup_lines) if startup_lines else startup_note

    rustc_v = ""
    if rustc:
        _ok, out, _ms, _e = run_once([rustc, "--version"], 30)
        rustc_v = out.splitlines()[0] if out else ""
    cpu = platform.processor() or platform.machine()
    now = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    suite_secs = time.perf_counter() - suite_t0

    # Heuristic: if native o3 word_count is several times slower than Rust
    # (and slower than Python), it is behaving like the pre-hashmap
    # insertion-ordered linear-scan map. Flag it so the run is not mistaken
    # for the post-hashmap native lane; the integrator re-runs after that
    # change lands.
    wc_note = ""
    if wc_medians.get("o3") and wc_medians.get("rust"):
        if wc_medians["o3"] > 3 * wc_medians["rust"]:
            wc_note = (f"NOTE: word_count o3 native median "
                       f"{wc_medians['o3']:.1f} ms is "
                       f"{wc_medians['o3'] / wc_medians['rust']:.1f}x the Rust median "
                       f"({wc_medians['rust']:.1f} ms) - this looks like pre-hashmap "
                       f"linear-scan map behaviour; treat the word_count o3 number "
                       f"as provisional pending the native hashmap change and re-run.")

    lines = []
    lines.append("# o3 benchmark results\n")
    lines.append(f"Generated: {now}  ")
    lines.append(f"Total suite wall time: {suite_secs:.1f} s  ")
    lines.append(f"Corpus: bench/text_corpus.txt - {corpus_info}  ")
    lines.append(f"Reps: {args.reps} timed runs per implementation after "
                 f"{args.warmup} warmup run(s); median reported.  ")
    lines.append(f"CPU/platform: {cpu} / {platform.platform()}  ")
    lines.append(f"Python: {sys.version.split()[0]}  ")
    lines.append(f"rustc: {rustc_v or 'not found'}  ")
    lines.append(f"o3: {o3_version or ('not found' if not o3 else 'unknown')}\n")

    lines.append("## Results (median ms, min in parentheses)\n")
    lines.append("| Benchmark | o3 native | Rust | Python | Checksum | "
                 "Checksums match | o3 vs best competitor |")
    lines.append("|---|---|---|---|---|---|---|")
    for r in rows:
        lines.append(f"| {r['name']} | {r['o3']} | {r['rust']} | {r['python']} "
                     f"| `{r['checksum']}` | {r['match']} | {r['ratio']} |")
    lines.append("")
    if geo is not None:
        lines.append(f"Geometric-mean speedup vs best competitor (per benchmark): "
                     f"**{geo:.2f}x**")
        lines.append(f"Bar (geomean > 1.0x AND o3 wins/ties within 2% on every "
                     f"benchmark AND all checksums match): "
                     f"**{'PASS' if bar_pass else 'FAIL'}**\n")
    else:
        lines.append("Geometric-mean speedup: not computable (o3 or competitor "
                     "missing/failed on at least one benchmark). "
                     "Bar: **FAIL (not met)**\n")

    lines.append("## o3 backend consistency (interp/vm vs native, full size, once each)\n")
    for r in rows:
        lines.append(f"- {r['name']}: {r['backends']}")
    lines.append("")
    lines.append("## Startup and native binary size\n")
    lines.append(startup_note + "\n")
    lines.append("## Failures\n")
    if failures:
        for bench_name, impl, err in failures:
            lines.append(f"- `{bench_name}` [{impl}]: {err}")
    else:
        lines.append("- none")
    lines.append("")
    lines.append("## Methodology\n")
    lines.append("- Same algorithm in all three languages per benchmark "
                 "(see the header comment in each bench/o3, bench/rust and "
                 "bench/python file); each program prints one checksum line.")
    lines.append("- o3: native binary built with `o3 build`. Rust: `rustc -O`. "
                 "Python: current interpreter.")
    lines.append("- Timing is whole-process wall time (subprocess); the "
                 "table reports the median of the timed reps with the "
                 "minimum in parentheses. The bar itself is computed "
                 "from medians only.")
    lines.append("- Sizes: numeric_sum 50,000,000 iterations; party_power "
                 "5,000,000 characters; fib sum 0..28 + recursive "
                 "fib_rec(36); word_count/text_ops(all tokens) over the "
                 "2,000,000-word bench/text_corpus.txt; histogram "
                 "20,000,000 LCG steps into 1000 buckets; matmul 384x384.")
    lines.append("- Go/C competitors were not available on this machine when "
                 "this suite was written (`gcc`/`go`/`cl` not on PATH); Rust "
                 "is the compiled-competitor proxy (see ACCEPTANCE.md).")
    if wc_note:
        lines.append(f"- {wc_note}")
    lines.append("")
    lines.append("## Sizing decisions (DECISIONS-style note)")
    lines.append("")
    lines.append("Follow-up #2 resized every kernel so whole-process timing "
                 "is not dominated by the ~5 ms Windows process-startup "
                 "floor (at the original sizes several kernels computed "
                 "in 0.5-2 ms). Target: Rust whole-process median >= ~30 ms "
                 "per rep, Python <= ~4 s per rep, same algorithm and "
                 "single-checksum discipline in all three languages. "
                 "Sizes were chosen by measuring Rust/Python (and native "
                 "o3 probes) at candidate sizes on this machine:")
    lines.append("")
    lines.append("- numeric_sum 2M -> 50M: at 20M Rust measured only ~14 ms "
                 "whole-process; at 50M ~28 ms with Python ~1.8 s/rep.")
    lines.append("- party_power 200k -> 5M: at 2M Rust measured ~16 ms; "
                 "at 5M ~33 ms with Python ~0.9 s/rep.")
    lines.append("- fib fib_rec(25) -> fib_rec(36) (iterative sum 0..28 "
                 "unchanged): Rust ~31 ms whole-process, Python ~1.5 s/rep. "
                 "Repeating identical recursive calls was rejected: LLVM "
                 "CSEs fib_rec(28)+fib_rec(28)+... into one call, so the "
                 "depth itself was raised instead.")
    lines.append("- histogram 5M -> 20M (integrator's set_at list idiom in "
                 "o3): Rust ~23 ms and Python ~4.5 s/rep at 20M - the two "
                 "targets cannot both hold here (Python/Rust ratio ~250x "
                 "for this loop), so the suggested 20M was kept and both "
                 "numbers are recorded as measured.")
    lines.append("- matmul 64 -> 384: at 192 Rust measured ~9 ms; at 384 "
                 "~41 ms with Python ~2.6 s/rep.")
    lines.append("- word_count corpus 320k -> 2M words (~13 MB, seed 42 "
                 "generator unchanged; an existing corpus under 10 MB is "
                 "regenerated): Rust ~53 ms, Python ~240 ms at 2M words.")
    lines.append("- text_ops now processes ALL corpus tokens in all three "
                 "languages (was first-1000): the take-first-N form did "
                 "not do the same work as o3's eager split and structurally "
                 "penalised it.")
    lines.append("- Reps: median remains the bar statistic (minimum 5 "
                 "reps); the min is now reported alongside the median so "
                 "startup/scheduling noise on shared machines is visible.")
    lines.append("- Binary selection: the harness now prefers "
                 "target/release over target/debug (O3_BIN still "
                 "overrides); this run used the release binary named in "
                 "the environment block above.")
    lines.append("")

    results_md = "\n".join(lines)
    (BENCH / "RESULTS.md").write_text(results_md, encoding="utf-8")

    print(results_md)
    print(f"wrote {BENCH / 'RESULTS.md'}")
    return 0 if bar_pass else 1


if __name__ == "__main__":
    sys.exit(main())
