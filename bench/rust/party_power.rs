// party_power: 5M characters (health, state); sum of powers.
//
// For i in 0..5000000:
//   health = ((i * 37) % 101) - 10
//   state  = Walking(speed = i % 7) if i % 3 == 0 else Idle if i % 3 == 1 else Dead
//   power += health * 2 + (speed if Walking else 0)   when health > 0
//
// Same algorithm in bench/o3/party_power.o3 and bench/python/party_power.py.
// Prints a single checksum line.

#[derive(Clone, Copy)]
enum State {
    Idle,
    Walking(i64),
    Dead,
}

#[derive(Clone, Copy)]
struct Character {
    health: i64,
    state: State,
}

fn main() {
    let mut party: Vec<Character> = Vec::with_capacity(5_000_000);
    for i in 0..5_000_000i64 {
        let health = ((i * 37) % 101) - 10;
        let state = match i % 3 {
            0 => State::Walking(i % 7),
            1 => State::Idle,
            _ => State::Dead,
        };
        party.push(Character { health, state });
    }

    let mut power: i64 = 0;
    for c in &party {
        if c.health > 0 {
            power += c.health * 2;
            if let State::Walking(speed) = c.state {
                power += speed;
            }
        }
    }
    println!("{}", power);
}
