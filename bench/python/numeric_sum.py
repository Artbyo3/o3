"""numeric_sum: sum_{x=0}^{49999999} (2*x if x % 3 == 0 else 0).

Same algorithm in bench/o3/numeric_sum.o3 and bench/rust/numeric_sum.rs.
Prints a single checksum line.
"""


def main():
    total = sum(x * 2 for x in range(50_000_000) if x % 3 == 0)
    print(total)


if __name__ == "__main__":
    main()
