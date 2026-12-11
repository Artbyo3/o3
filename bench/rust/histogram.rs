// histogram: 20M LCG values into 1000 buckets.
//
// state = 12345
// repeat 20000000 times:
//     state = (state * 1103515245 + 12345) % 2147483648
//     buckets[state % 1000] += 1
// checksum = sum(buckets[i] * (i + 1) for i in 0..1000)
//
// Same algorithm in bench/o3/histogram.o3 and bench/python/histogram.py.
// Prints a single checksum line.

fn main() {
    let mut buckets = vec![0i64; 1000];
    let mut state: i64 = 12345;
    for _ in 0..20_000_000 {
        state = (state * 1103515245 + 12345) % 2147483648;
        buckets[(state % 1000) as usize] += 1;
    }
    let checksum: i64 = buckets
        .iter()
        .enumerate()
        .map(|(i, c)| c * (i as i64 + 1))
        .sum();
    println!("{}", checksum);
}
