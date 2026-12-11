// matmul_small: 384x384 integer matrix multiply, checksum = sum of C entries.
//
// A[i][j] = ((i * 7 + j * 13) % 17) - 8
// B[i][j] = ((i * 11 + j * 5) % 13) - 6
// C = A * B (standard triple loop)
//
// Same algorithm in bench/o3/matmul_small.o3 and bench/python/matmul_small.py.
// Prints a single checksum line.

const N: usize = 384;

fn main() {
    let mut a = vec![vec![0i64; N]; N];
    let mut b = vec![vec![0i64; N]; N];
    for i in 0..N {
        for j in 0..N {
            a[i][j] = (((i * 7 + j * 13) % 17) as i64) - 8;
            b[i][j] = (((i * 11 + j * 5) % 13) as i64) - 6;
        }
    }
    let mut total: i64 = 0;
    for i in 0..N {
        for j in 0..N {
            let mut s: i64 = 0;
            for k in 0..N {
                s += a[i][k] * b[k][j];
            }
            total += s;
        }
    }
    println!("{}", total);
}
