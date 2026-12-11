// word_count: word frequencies over bench/text_corpus.txt (2M words).
// Top word = highest count, ties broken by lexicographically smallest word.
// Prints one line: top=<word> total=<n> distinct=<n>
//
// Same algorithm in bench/o3/word_count.o3 and bench/python/word_count.py.
// Run from the repository root (the corpus path is relative to it).

use std::collections::HashMap;

fn main() {
    let text = std::fs::read_to_string("bench/text_corpus.txt").expect("read corpus");
    let mut counts: HashMap<&str, i64> = HashMap::new();
    let mut total: i64 = 0;
    for w in text.split_whitespace() {
        *counts.entry(w).or_insert(0) += 1;
        total += 1;
    }
    let mut top: &str = "";
    let mut top_count: i64 = -1;
    for (w, c) in &counts {
        if *c > top_count || (*c == top_count && *w < top) {
            top = w;
            top_count = *c;
        }
    }
    println!("top={} total={} distinct={}", top, total, counts.len());
}
