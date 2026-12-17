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


def stw_chain(joins):
    """Build the physical path, then allocate pads on the contracted path."""
    starts = [0]
    for join in joins:
        starts.append(starts[-1] + (3 if join == "S" else 4))
    caps = [3] * (starts[-1] + 4)
    # cuts[t]: first core of train t; one trailing sentinel.
    cuts = [0]
    for i, join in enumerate(joins):
        a = starts[i + 1]
        if join == "S":
            caps[a] = 9
        else:
            cuts.append(i + 1)
            caps[a-1:a+1] = [6 if join == "T" else 9] * 2
    cuts.append(len(starts))
    direct = joins.replace("S", "")
    pads = []
    i = 0
    while i < len(direct):
        if direct[i] == "W":
            i += 1
        else:
            paired = direct.startswith("TT", i)
            pads.append((cuts[i+1], cuts[i+2] if paired else None))
            i += 2 if paired else 1

    def table(s):
        rows = []
        for phases in product(PHASES, repeat=len(starts)):
            colors = [()] * len(caps)
            for a, phase in zip(starts, phases, strict=True):
                for offset, color in enumerate(core(phase, s)):
                    colors[a + offset] += (color,)
            for i, join in enumerate(joins):
                if join == "W":  # Left core sends its missing color rightward.
                    colors[starts[i+1]] += (phases[i][1 if s else 2],)
            for bits in product(BITS, repeat=len(pads)):
                row = colors.copy()
                for k, (first, stop) in zip(bits, pads, strict=True):
                    a = starts[first]
                    row[a-1] += (k,)
                    row[a] += (k ^ s,)
                    if stop is not None:
                        # XOR the permutation parities across the entire carrier.
                        e = sum((x > y) + (x > z) + (y > z)
                                for x, y, z in phases[first:stop]) % 2
                        b = starts[stop]
                        row[b-1] += (k ^ s ^ e,)
                        row[b] += (k ^ e,)
                rows.append(tuple(row))
        return rows

    return tuple(caps), table, starts, cuts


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


def conditional_replay(rows, starts, cuts, matching):
    """Use actual shares, not the construction's random seeds, at fixed secret."""
    r = len(starts)
    # At a shared site the two coordinates are (previous y, next x).
    def project(row, i, j):
        phases = tuple((row[a][int(a > 0 and a == starts[h-1] + 3)], row[a+3][0])
                       for h, a in enumerate(starts) if cuts[i] <= h < cuts[j])
        bits = tuple(row[starts[cuts[t+1]]][1] for t in matching if i <= t < j)
        return phases, bits

    n = len(cuts) - 1
    assert len({project(row, 0, n) for row in rows}) == len(rows) == 6**r * 2**len(matching)
    count = i = 0
    obs = set()
    while i < n:
        j = i + (2 if i in matching else 1)
        assert all(a+1 not in obs and a+1 < starts[cuts[i]] for a in obs)
        assert all(starts[cuts[t+1]] in obs for t in matching if t < i)
        bins = {}
        prior = {}
        for row in rows:
            z = tuple(row[a] for a in sorted(obs))
            old = project(row, 0, i)
            assert prior.setdefault(z, old) == old
            bins.setdefault(z, Counter())[project(row, i, j)] += 1
        size = 6**(cuts[j]-cuts[i]) * (2 if i in matching else 1)
        assert all(len(b) == size and len(set(b.values())) == 1 for b in bins.values())
        count += len(bins)
        # Read AD on all but the last core of each train, then AC.
        for t in range(i, j):
            for h in range(cuts[t], cuts[t+1]):
                a = starts[h]
                obs.update((a, a + (2 if h+1 == cuts[t+1] else 3)))
        i = j
    return count


def replay_stw():
    words = views = cases = laws = prefixes = 0
    for s in BITS:
        assert len({core(p, s)[::2] for p in PHASES}) == 6  # AC reads a phase.
    for r in range(2, 12):
        for joins in map("".join, product("TW", repeat=r-1)):
            for matching in maximum_matchings(joins):
                prefixes += check_prefixes(r, matching)
    for r in range(1, 5):
        for joins in map("".join, product("STW", repeat=r-1)):
            caps, table, starts, cuts = stw_chain(joins)
            matchings = maximum_matchings(joins.replace("S", ""))
            expected = 6**r * 2**len(matchings[0])
            tables = [table(s) for s in BITS]
            views += verify("chain " + (joins or "single core"), caps,
                            tables.__getitem__, expected, maximal_only=True)
            for matching in matchings:
                for rows in tables:
                    laws += conditional_replay(rows, starts, cuts, matching)
                cases += 1
            words += 1
    print(f"S/T/W finite replays: {words} words (1-4 cores), {views} maximal views; "
          f"{cases} maximum matchings, {laws} conditional laws; "
          f"{prefixes} T/W conditioning prefixes (geometry only, 2-11 cores)")
    assert (words, views, cases, laws) == (40, 2039, 46, 11684)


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
    replay_stw()


if __name__ == "__main__":
    main()
