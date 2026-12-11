// numeric_sum: sum_{x=0}^{49999999} (2*x if x % 3 == 0 else 0).
// Same algorithm in bench/o3/numeric_sum.o3 and bench/python/numeric_sum.py.
// Prints a single checksum line.

fn main() {
    let total: i64 = (0..50_000_000i64)
        .filter(|x| x % 3 == 0)
        .map(|x| x * 2)
        .sum();
    println!("{}", total);
}
