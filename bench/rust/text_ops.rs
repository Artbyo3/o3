// text_ops: upper/trim/contains/len over ALL corpus tokens.
//
// tokens = whitespace-split of bench/text_corpus.txt (all tokens, no take-N:
// an eager-split implementation in o3 does the same total work as the
// lazy iterators in Rust/Python only when every token is processed).
// for each token w:
//     u = upper(trim(w))
//     total += len(u) * 2 if contains(u, "E") else len(u)
//
// Same algorithm in bench/o3/text_ops.o3 and bench/python/text_ops.py.
// Run from the repository root. Prints a single checksum line.

fn main() {
    let text = std::fs::read_to_string("bench/text_corpus.txt").expect("read corpus");
    let mut total: i64 = 0;
    for w in text.split_whitespace() {
        let u = w.trim().to_uppercase();
        if u.contains('E') {
            total += (u.len() as i64) * 2;
        } else {
            total += u.len() as i64;
        }
    }
    println!("{}", total);
}
