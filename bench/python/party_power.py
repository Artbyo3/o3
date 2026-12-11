"""party_power: 5M characters (health, state); sum of powers.

For i in 0..5000000:
  health = ((i * 37) % 101) - 10
  state  = Walking(speed = i % 7) if i % 3 == 0 else Idle if i % 3 == 1 else Dead
  power += health * 2 + (speed if Walking else 0)   when health > 0

Same algorithm in bench/o3/party_power.o3 and bench/rust/party_power.rs.
Prints a single checksum line.
"""

# state kinds: 0 = Idle, 1 = Walking, 2 = Dead (speed only for Walking)


def main():
    party = []
    for i in range(5_000_000):
        health = ((i * 37) % 101) - 10
        if i % 3 == 0:
            state, speed = 1, i % 7
        elif i % 3 == 1:
            state, speed = 0, 0
        else:
            state, speed = 2, 0
        party.append((health, state, speed))

    power = 0
    for health, state, speed in party:
        if health > 0:
            power += health * 2
            if state == 1:
                power += speed
    print(power)


if __name__ == "__main__":
    main()
