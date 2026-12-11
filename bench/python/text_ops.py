"""text_ops: upper/trim/contains/len over ALL corpus tokens.

tokens = whitespace-split of bench/text_corpus.txt (all tokens, no take-N:
an eager-split implementation in O3 does the same total work as the
lazy iterators in Python/Rust only when every token is processed).
for each token w:
    u = upper(trim(w))
    total += len(u) * 2 if contains(u, "E") else len(u)

Same algorithm in bench/o3/text_ops.o3 and bench/rust/text_ops.rs.
Run from the repository root. Prints a single checksum line.
"""


def main():
    with open("bench/text_corpus.txt", encoding="utf-8") as f:
        tokens = f.read().split()
    total = 0
    for w in tokens:
        u = w.strip().upper()
        if "E" in u:
            total += len(u) * 2
        else:
            total += len(u)
    print(total)


if __name__ == "__main__":
    main()
