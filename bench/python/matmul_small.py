"""matmul_small: 384x384 integer matrix multiply, checksum = sum of C entries.

A[i][j] = ((i * 7 + j * 13) % 17) - 8
B[i][j] = ((i * 11 + j * 5) % 13) - 6
C = A * B (standard triple loop)

Same algorithm in bench/o3/matmul_small.o3 and bench/rust/matmul_small.rs.
Prints a single checksum line.
"""

N = 384


def main():
    a = [[((i * 7 + j * 13) % 17) - 8 for j in range(N)] for i in range(N)]
    b = [[((i * 11 + j * 5) % 13) - 6 for j in range(N)] for i in range(N)]
    total = 0
    for i in range(N):
        for j in range(N):
            s = 0
            for k in range(N):
                s += a[i][k] * b[k][j]
            total += s
    print(total)


if __name__ == "__main__":
    main()
