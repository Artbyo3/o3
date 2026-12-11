"""word_count: word frequencies over bench/text_corpus.txt (2M words).

Top word = highest count, ties broken by lexicographically smallest word.
Prints one line: top=<word> total=<n> distinct=<n>

Same algorithm in bench/o3/word_count.o3 and bench/rust/word_count.rs.
Run from the repository root (the corpus path is relative to it).
"""
from collections import Counter


def main():
    with open("bench/text_corpus.txt", encoding="utf-8") as f:
        text = f.read()
    words = text.split()
    counts = Counter(words)
    top_count = max(counts.values())
    top = min(w for w, c in counts.items() if c == top_count)
    print(f"top={top} total={len(words)} distinct={len(counts)}")


if __name__ == "__main__":
    main()
