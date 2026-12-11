"""histogram: 20M LCG values into 1000 buckets.

state = 12345
repeat 20000000 times:
    state = (state * 1103515245 + 12345) % 2147483648
    buckets[state % 1000] += 1
checksum = sum(buckets[i] * (i + 1) for i in 0..1000)

Same algorithm in bench/o3/histogram.o3 and bench/rust/histogram.rs.
Prints a single checksum line.
"""


def main():
    buckets = [0] * 1000
    state = 12345
    for _ in range(20_000_000):
        state = (state * 1103515245 + 12345) % 2147483648
        buckets[state % 1000] += 1
    checksum = sum(buckets[i] * (i + 1) for i in range(1000))
    print(checksum)


if __name__ == "__main__":
    main()
