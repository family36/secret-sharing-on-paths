"""Independent, deterministic construction replays for the revision.

No manuscript planner is imported. The checks are finite regression examples,
not proofs of the general necessary conditions or of claims about all inputs.
"""
from collections import Counter
from itertools import combinations, permutations, product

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


def verify(name, cap, table, expected_n=None, *, maximal_only=False):
    rows0, rows1 = table(0), table(1)
    n = len(cap)
    assert rows0 and len(rows0) == len(rows1)
    if expected_n is not None:
        assert len(rows0) == len(rows1) == expected_n, (name, len(rows0), expected_n)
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
    if maximal_only:
        # Every independent view is a projection of a maximal one.
        obs = [o for o in obs if all(any(abs(i-j) <= 1 for j in o) for i in range(n))]
    assert all(projection_counts(rows0, o) == projection_counts(rows1, o) for o in obs)
    kind = "maximal independent sets" if maximal_only else "independent sets"
    print(f"{name}: PASS; N={len(rows0)}, {n-1} edges, {len(obs)} {kind}; caps={actual}")
    return len(obs)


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


def example_join_six_seven(s):
    rows = []
    for p, q in product(PHASES, repeat=2):
        x, b, c, y = core(p, s)
        u, f, g, v = core(q, s)
        ell = y if s else p[2]
        rho = u if s else q[2]
        rows.append((x, b, c, (y, rho == 0), (u, ell) if u else (u,), f, g, v))
    return rows


def example_tight_join(s):
    rows = []
    for p, q, k in product(PHASES, PHASES, BITS):
        x, b, c, y = core(p, s)
        u, f, g, v = core(q, s)
        rows.append((x, b, c, (y, k), (u, k ^ s), f, g, v))
    return rows


def core_chain(joins):
    # S identifies two flanks; R and L send the source's missing color.
    starts = [0]
    for join in joins:
        starts.append(starts[-1] + (3 if join == "S" else 4))
    if any(a == "L" and b == "R" for a, b in zip(joins, joins[1:])):
        raise ValueError("A core cannot send through both flanks")
    caps = [3] * (starts[-1] + 4)
    for i, join in enumerate(joins):
        caps[starts[i] + 3 if join == "L" else starts[i + 1]] = 9

    def table(secret):
        rows = []
        for phases in product(PHASES, repeat=len(starts)):
            row = [()] * len(caps)
            for a, phase in zip(starts, phases, strict=True):
                for offset, color in enumerate(core(phase, secret)):
                    row[a + offset] += (color,)
            for i, join in enumerate(joins):
                if join == "R":
                    row[starts[i + 1]] += (phases[i][1 if secret else 2],)
                elif join == "L":
                    row[starts[i] + 3] += (phases[i + 1][0 if secret else 2],)
            rows.append(tuple(row))
        return rows

    return tuple(caps), table


def tw_chain(joins):
    """All joins are direct. Pair consecutive tight edges left to right."""
    r = len(joins) + 1
    caps = [3] * (4 * r)
    for i, join in enumerate(joins):
        caps[4*i+3:4*i+5] = [6 if join == "T" else 9] * 2
    pads = []
    i = 0
    while i < len(joins):
        if joins[i] == "W":
            i += 1
        else:
            paired = joins.startswith("TT", i)
            pads.append((i, paired))
            i += 2 if paired else 1

    def table(s):
        rows = []
        for phases in product(PHASES, repeat=r):
            colors = [(x,) for p in phases for x in core(p, s)]
            for i, join in enumerate(joins):
                if join == "W":  # D_i sends its missing color to A_{i+1}.
                    colors[4*i+4] += (phases[i][1 if s else 2],)
            for bits in product(BITS, repeat=len(pads)):
                row = colors.copy()
                for k, (i, paired) in zip(bits, pads, strict=True):
                    row[4*i+3] += (k,)
                    row[4*i+4] += (k ^ s,)
                    if paired:
                        x, y, z = phases[i+1]
                        e = ((x > y) + (x > z) + (y > z)) % 2
                        row[4*i+7] += (k ^ s ^ e,)
                        row[4*i+8] += (k ^ e,)
                rows.append(tuple(row))
        return rows

    return tuple(caps), table


def maximum_matchings(joins):
    # Brute force, independent of the greedy pad allocation above.
    tight = [i for i, join in enumerate(joins) if join == "T"]
    for k in range(len(tight), -1, -1):
        candidates = [m for m in combinations(tight, k)
                      if all(i+1 < j for i, j in zip(m, m[1:]))]
        if candidates:
            return candidates


def check_prefixes(r, matching):
    # Tile by matched pairs and remaining singletons. Read AC on every
    # previous core, including A_{j+1} for each earlier selected join j.
    start = count = 0
    while start < r:
        stop = start + (2 if start in matching else 1)
        obs = {4*j + a for j in range(start) for a in (0, 2)}
        assert all(i+1 not in obs for i in obs)
        assert obs.isdisjoint(range(4*start-1, 4*stop+1))
        assert all(4*(j+1) in obs for j in matching if j < start)
        start = stop
        count += 1
    assert start == r and count == r - len(matching)
    return count


def replay_tw():
    words = views = prefixes = 0
    for s in BITS:
        assert len({core(p, s)[::2] for p in PHASES}) == 6  # AC reads a phase.
    for r in range(2, 12):
        for joins in map("".join, product("TW", repeat=r-1)):
            matchings = maximum_matchings(joins)
            for matching in matchings:
                prefixes += check_prefixes(r, matching)
            if r <= 4:
                caps, table = tw_chain(joins)
                expected = 6**r * 2**len(matchings[0])
                views += verify("direct chain " + joins, caps, table, expected,
                                maximal_only=True)
                words += 1
    assert (words, views) == (14, 818)
    print(f"T/W finite replays: {words} words (2-4 cores), {views} maximal views; "
          f"{prefixes} conditioning prefixes (geometry only, 2-11 cores)")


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
    verify("tight two-core join (6,6)", (3,3,3,6,6,3,3,3), example_tight_join, 72)
    verify("soft two-core join (6,7)", (3,3,3,6,7,3,3,3), example_join_six_seven, 36)
    verify("reflected soft join (7,6)", (3,3,3,7,6,3,3,3),
           lambda s: [row[::-1] for row in example_join_six_seven(s)], 36)
    verify("two-core join (5,8)", (3,3,3,5,8,3,3,3),
           lambda s: [bridge_five_eight(s,p,q) for p,q in product(PHASES,repeat=2)], 36)
    for length in (1, 2):
        for joins in map("".join, product("SLR", repeat=length)):
            if "LR" not in joins:
                caps, table = core_chain(joins)
                verify("core chain " + joins, caps, table, 6 ** (length + 1))
    replay_tw()


if __name__ == "__main__":
    main()
