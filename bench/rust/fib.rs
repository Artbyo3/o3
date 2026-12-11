// fib: checksum = (sum of fib(i) for i in 0..28) + fib_rec(36).
// fib(i) here is computed iteratively; fib_rec is the naive recursive
// version, identical in all three implementations.
// Same algorithm in bench/o3/fib.o3 and bench/python/fib.py.
// Prints a single checksum line.

fn fib_rec(n: i64) -> i64 {
    if n < 2 {
        n
    } else {
        fib_rec(n - 1) + fib_rec(n - 2)
    }
}

fn main() {
    let mut total: i64 = 0;
    let (mut a, mut b) = (0i64, 1i64);
    for _ in 0..28 {
        // fib(0) .. fib(27)
        total += a;
        let nxt = a + b;
        a = b;
        b = nxt;
    }
    total += fib_rec(36);
    println!("{}", total);
}
