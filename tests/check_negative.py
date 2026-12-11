#!/usr/bin/env python3
"""Run the negative conformance tests through `o3 check --json`.

Each tests/conformance/negative/*.o3 file must FAIL checking
(ok == false, non-zero exit) and the combined diagnostics output must
contain the substring stored in the sibling *.o3.expected_err file
(case-insensitive). See also tests/conformance/README.md for why these
live outside the positive `o3 test` harness.

Usage:  python tests/check_negative.py [--o3 PATH]
Exit:   0 = all negative tests behave as expected, 1 = a failure,
        2 = o3 binary not found.
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NEG_DIR = ROOT / "tests" / "conformance" / "negative"


def find_o3(explicit=None):
    if explicit:
        return explicit
    env = os.environ.get("O3_BIN")
    if env:
        return env
    candidates = [
        ROOT / "target" / "debug" / "o3.exe",
        ROOT / "target" / "debug" / "o3",
        ROOT / "target" / "release" / "o3.exe",
        ROOT / "target" / "release" / "o3",
        ROOT / "target-vm" / "debug" / "o3.exe",
        ROOT / "target-frontend" / "debug" / "o3.exe",
        ROOT / "target-native" / "debug" / "o3.exe",
    ]
    for lane_dir in ("target-vm", "target-frontend", "target-native"):
        for prof in ("debug", "release"):
            base = ROOT / lane_dir / prof
            candidates.append(base / "o3.exe")
            candidates.append(base / "o3")
    for c in candidates:
        if c.exists():
            return str(c)
    which = shutil.which("o3")
    if which:
        return which
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--o3", default=None, help="path to o3 binary")
    args = ap.parse_args()

    o3 = find_o3(args.o3)
    if not o3:
        print("check_negative: o3 binary not found (looked in target/, "
              "target-*/ and PATH; or run `cargo build`)")
        return 2

    files = sorted(NEG_DIR.glob("*.o3"))
    if not files:
        print(f"check_negative: no negative tests in {NEG_DIR}")
        return 1

    passed = failed = 0
    for f in files:
        needle_path = f.with_name(f.name + ".expected_err")
        needle = ""
        if needle_path.exists():
            for line in needle_path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    needle = line.strip()
                    break
        proc = subprocess.run(
            [o3, "check", str(f), "--json"],
            capture_output=True, text=True, timeout=60,
        )
        haystack = (proc.stdout + "\n" + proc.stderr)
        ok_false = proc.returncode != 0
        parsed_ok = None
        try:
            parsed_ok = json.loads(proc.stdout).get("ok")
            ok_false = ok_false and parsed_ok is False
        except Exception:
            pass
        needle_ok = (not needle) or (needle.lower() in haystack.lower())
        if ok_false and needle_ok:
            passed += 1
            print(f"PASS {f.name} (rejected; contains '{needle}')")
        else:
            failed += 1
            print(f"FAIL {f.name}: exit={proc.returncode} ok={parsed_ok} "
                  f"needle='{needle}' found={needle_ok}")
            excerpt = haystack.strip().replace("\n", " ")[:400]
            print(f"  output: {excerpt}")

    print(f"check_negative: {passed} passed, {failed} failed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
