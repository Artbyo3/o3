"""fib: checksum = (sum of fib(i) for i in 0..28) + fib_rec(36).

fib(i) here is computed iteratively; fib_rec is the naive recursive
version, identical in all three implementations.
Same algorithm in bench/o3/fib.o3 and bench/rust/fib.rs.
Prints a single checksum line.
"""


def fib_rec(n):
    if n < 2:
        return n
    return fib_rec(n - 1) + fib_rec(n - 2)


def main():
    total = 0
    a, b = 0, 1
    for _ in range(28):  # fib(0) .. fib(27)
        total += a
        a, b = b, a + b
    total += fib_rec(36)
    print(total)


if __name__ == "__main__":
    main()
