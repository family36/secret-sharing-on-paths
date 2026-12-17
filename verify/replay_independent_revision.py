"""Independent, deterministic construction replays for the revision.

No manuscript planner is imported. The checks are finite regression examples,
not proofs of the general necessary conditions or of claims about all inputs.
"""
from collections import Counter
from itertools import permutations, product

PHASES = list(permutations(range(3)))
BITS = (0, 1)


def independent_sets(n):
    return [
        tuple(i for i in range(n) if mask >> i & 1)
        for mask in range(1 << n)
        if not mask & (mask << 1)
    ]


def projection_counts(rows, obs):
    return Counter(tuple(row[i] for i in obs) for row in rows)


def verify(name, cap, table):
    rows0, rows1 = table(0), table(1)
    n = len(cap)
    assert rows0 and len(rows0) == len(rows1)
    assert all(len(row) == n for row in rows0 + rows1)
    actual = tuple(len({row[i] for row in rows0 + rows1}) for i in range(n))
    assert all(a <= c for a, c in zip(actual, cap, strict=True))
    assert all(
        projection_counts(rows0, (i, i + 1)).keys().isdisjoint(
            projection_counts(rows1, (i, i + 1))
        )
        for i in range(n - 1)
    )
    obs = independent_sets(n)
    assert all(projection_counts(rows0, o) == projection_counts(rows1, o) for o in obs)
    print(f"{name}: PASS; N={len(rows0)}, {n-1} edges, {len(obs)} independent sets; caps={actual}")


def core(q, s):
    x, y, z = q
    return (x, z, z, y) if s else (x, x, y, y)


def example_five(s, augmented=False):
    rows = []
    for q, k in product(PHASES, BITS):
        x, b, c, y = core(q, s)
        t = (k ^ s, (c-x) % 3)
        if augmented:
            t += (y if s else q[2],)
        rows.append((x, b, c, (y, k), t))
    return rows


def example_four_symbols_at_receiver(s):
    rows = []
    for q, k, l in product(PHASES, BITS, BITS):
        x, b, c, y = core(q, s)
        rows.append((x, b, c, (y, k), (k ^ s, l), l ^ s))
    return rows


def example_eight(s):
    rows = []
    for p, q in product(PHASES, repeat=2):
        left, right = core(p, s), core(q, s)
        mark = p[1] if s else p[2]
        rows.append(left + ((right[0], mark),) + right[1:])
    return rows


def example_clip_nine(s):
    return [
        left[:3] + ((left[3], right[0]),) + right[1:]
        for p, q in product(PHASES, repeat=2)
        for left, right in [(core(p, s), core(q, s))]
    ]


def bridge_five_eight(s, p, q):
    x, b, c, y = core(p, s)
    u, f, g, v = core(q, s)
    mark_left = p[1] if s else p[2]
    mark_right = q[0] if s else q[2]
    left = (y, mark_right == 0) if y != 0 else (y,)
    right = (u, mark_left) if u != 0 else (u, mark_left == 0)
    return (x, b, c, left, right, f, g, v)


def example_window_eleven(s):
    rows = []
    for p, q, k, l in product(PHASES, PHASES, BITS, BITS):
        rest = tuple(reversed(bridge_five_eight(s, p, q)))
        rows.append((k ^ s, k, (k ^ s, l), (rest[0], l ^ s)) + rest[1:])
    return rows


def example_exception_nine(s):
    rows = []
    for q, k, m, p in product(PHASES, BITS, BITS, BITS):
        x, b, c, y = core(q, s)
        e = sum(q[i] > q[j] for i in range(3) for j in range(i + 1, 3)) % 2
        rows.append((
            k, (x, k ^ s), b, c, (y, k ^ s ^ e), (k ^ e, m ^ s),
            m, (m ^ s, p), p ^ s,
        ))
    return rows


def main():
    verify("five-site valid source", (3, 3, 3, 6, 4), example_five)
    obs = (1, 4)  # B and augmented T
    a = projection_counts(example_five(0, True), obs)
    b = projection_counts(example_five(1, True), obs)
    assert a.keys().isdisjoint(b)
    print("five-site scope counterexample: augmented B,T supports are disjoint")
    verify("six-site conditional support", (3, 3, 3, 6, 4, 2),
           example_four_symbols_at_receiver)
    for secret in BITS:
        assert len({r[4] for r in example_four_symbols_at_receiver(secret)
                    if (r[0], r[2]) == (0, 1)}) == 4
    print("six-site conditional support: four symbols remain after either secret")
    verify("eight-site 36-tape word", (3, 3, 3, 9, 9, 3, 3, 3), example_eight)
    verify("shared flank clipping witness", (3, 3, 3, 9, 3, 3, 3), example_clip_nine)
    cap = (3, 3, 5, 8, 3, 3, 8, 5, 3, 3, 3)
    verify("right eleven-site window", cap, example_window_eleven)
    verify("left eleven-site window", cap[::-1],
           lambda s: [row[::-1] for row in example_window_eleven(s)])
    verify("four-edge exception", (2, 6, 3, 3, 6, 4, 3, 4, 2), example_exception_nine)


if __name__ == "__main__":
    main()
