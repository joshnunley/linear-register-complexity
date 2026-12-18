"""Replay fixed-message affine programs on all inputs of small instances."""

from itertools import product
from random import Random

from exact_linear import Field, identity, transpose
from linear_instructions import profile
from messages import messages


def check(t, a, slots, q, size):
    f = Field(q)
    encode, programs, promised = messages(t, a, slots, q, size)
    d, cuts = profile(t, a, slots, q)
    k = max(h-b for h, b in cuts)
    initial = cuts[0][0]
    n = len(t[0])
    expected = min(size, q**(k-initial)) * q**(n-d-k)
    assert promised == expected and 1 <= len(programs) <= size

    def apply(m, x):
        return tuple(sum(u*v for u, v in zip(row, x, strict=True)) % q for row in m)

    for program in programs:
        for (m, b), slot in zip(program, slots, strict=True):
            changes = tuple(tuple(a-int(i == j) for i, a in enumerate(col))
                            for j, col in enumerate(transpose(m)))
            assert f.rank(tuple(slot)+changes+(b,)) == f.rank(slot)
    good = 0
    for x in product(range(q), repeat=n):
        y = apply(t, x)
        label = encode(y)
        assert 0 <= label < size
        for m, b in programs[label]:
            y = tuple((u+v) % q for u, v in zip(apply(m, y), b, strict=True))
        good += y == apply(a, x)
    assert good == expected, (q, size, d, cuts, promised, good)
    return good


def run():
    # A large alphabet with just one requested label must stay small.
    p = 2**31 - 1
    pair = identity(2)
    _, programs, count = messages(pair, pair[::-1], (pair[:1], pair[1:]), p, 1)
    assert len(programs) == 1 and count == p
    units = identity(6)
    goal = units[3:] + units[:3]
    slots = (units[:3], units[3:])
    curve = tuple(check(units, goal, slots, 2, s) for s in (1, 2, 3, 4, 5, 8, 9))
    assert curve == (8, 16, 24, 32, 40, 64, 64)
    print(f"Two three-bit blocks swapped on 64 inputs, 1/2/3/4/5/8/9 symbols give {curve}")
    # Lose an input scalar at the start and request it in a writable output.
    t = units[:4] + ((0,)*6,)
    a = units[2:4] + units[:2] + (units[4],)
    slots = (identity(5)[:2], identity(5)[2:])
    capped = tuple(check(t, a, slots, 2, s) for s in (1, 2, 3, 4, 5, 8))
    assert capped == (8, 16, 24, 32, 32, 32)
    print(f"Hidden fifth bit, 1/2/3/4/5/8 symbols give {capped} of 64")
    rng = Random(6041)
    count = 0
    for q in (2, 3, 5):
        def matrix(m, n):
            return tuple(tuple(rng.randrange(q) for _ in range(n)) for _ in range(m))
        for _ in range(60):
            n = rng.randrange(1, 5)
            w = rng.randrange(1, 5)
            t, a = matrix(w, n), matrix(w, n)
            slots = tuple(matrix(rng.randrange(w+1), w) for _ in range(rng.randrange(5)))
            check(t, a, slots, q, rng.randrange(1, 7))
            count += 1
    print(f"Replayed fixed-message programs on all inputs of {count} rectangular instances")


if __name__ == "__main__":
    run()
