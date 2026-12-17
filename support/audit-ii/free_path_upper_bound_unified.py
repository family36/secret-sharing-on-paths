"""Unified constructive upper-bound algorithm and verifier for binary perfect
secret sharing on arbitrary feasible paths, achieving N = 6^q * 2^b <= M(n).

Python 3.10+, standard library only.
Run: python3 -I -B free_path_upper_bound_unified.py
"""
from collections import Counter
from itertools import permutations, product
import random

PS = tuple(permutations(range(3)))


def perm_parity(p):
    return ((p[0] > p[1]) + (p[0] > p[2]) + (p[1] > p[2])) & 1


def core_row(s, p):
    x, y, z = p
    return (x, x, y, y) if s == 0 else (x, z, z, y)


def missing_color(p, s, side):
    x, y, z = p
    return z if s == 0 else (y if side == "R" else x)


def bridge2_vals(use, p, q, s, R):
    yp, uq = p[1], q[0]
    ma = missing_color(p, s, "R")
    mb = missing_color(q, s, "L")
    if use == (3, 9):
        return yp, (uq, ma)
    if use == (5, 8):
        d = (yp, mb == 0) if yp else (yp, None)
        e = (uq, ma) if uq else (uq, ma == 0)
        return d, e
    if use == (6, 6):
        return (yp, R), (uq, R ^ s)
    if use == (9, 3):
        return (yp, mb), uq
    if use == (8, 5):
        return ((yp, mb) if yp else (yp, mb == 0)), ((uq, ma == 0) if uq else (uq, None))
    raise ValueError(use)


def bridge3_vals(d, v, p, q, s, R, classic):
    yp, uq = p[1], q[0]
    l = missing_color(p, s, "R")
    r = missing_color(q, s, "L")
    if classic:
        return yp, (l, r), uq

    def info(a, col, m):
        if a <= 4:
            return col, m, False
        if a == 5:
            return ((col, R ^ s) if col else (col, None)), (m == 0), (m != 0)
        return (col, R ^ s), None, True

    D, L, la = info(d, yp, l)
    V, U, ra = info(v, uq, r)
    return D, (L, U, R if la or ra else None), V


def profile(d):
    assert d >= 3
    return (3, 0) if d <= 4 else (2, 1) if d == 5 else (1, 1)


def max_star_cover(route, forced):
    """Maximum-size independent set of internal centers containing `forced`."""
    forced_set = set(forced)
    if any(u in forced_set and v in forced_set for u, v in zip(route, route[1:])):
        return None
    internal = route[1:-1]
    blocked = set()
    for idx, v in enumerate(internal):
        if v in forced_set:
            blocked.add(idx)
            if idx - 1 >= 0:
                blocked.add(idx - 1)
            if idx + 1 < len(internal):
                blocked.add(idx + 1)
    centers = set(forced_set)
    i = 0
    while i < len(internal):
        if i in blocked:
            i += 1
            continue
        j = i
        while j < len(internal) and j not in blocked:
            j += 1
        for k in range(i, j, 2):
            centers.add(internal[k])
        i = j
    assert not any(u in centers and v in centers for u, v in zip(route, route[1:]))
    stars = [(route[k], route[k - 1], route[k + 1])
             for k in range(1, len(route) - 1) if route[k] in centers]
    edges = [(u, v) for u, v in zip(route, route[1:]) if u not in centers and v not in centers]
    return stars + edges


def M_bound(n):
    r = (n - 1) // 3
    rem = (n - 1) % 3
    return (6 ** r) if rem == 0 else 2 * (6 ** r)


def build_unified_plan(c):
    """Return a unified constructive plan achieving N <= M(n), or None if infeasible."""
    c = tuple(c)
    n = len(c)
    if n == 1:
        return ("unit",) if c[0] >= 1 else None
    if n < 1 or min(c) < 2:
        return None

    # Stage 1: splits at internal cap-2 or internal (3,3,3)
    two = next((i for i in range(1, n - 1) if c[i] == 2), None)
    triple = next((i for i in range(1, n - 3) if c[i:i + 3] == (3, 3, 3)), None)
    if two is not None or triple is not None:
        i, q, k = (two, 2, 1) if two is not None else (triple, 3, 3)
        left = build_unified_plan(c[:i - 1] + (c[i - 1] // q,))
        right = build_unified_plan((c[i + k] // q,) + c[i + k + 1:])
        if left is None or right is None:
            return None
        return ("split", q, i, left, right)

    # Stage 2: coreless body
    cores = [i for i in range(1, n - 2) if c[i:i + 2] == (3, 3)]
    if not cores:
        stars = max_star_cover(list(range(n)), [j for j in range(1, n - 1) if c[j] <= 3])
        return ("body", n, [], [("plain", stars)], []) if stars is not None else None

    # Stage 3: core body with maximum star covers
    sends = set()

    def emit(ci):
        if ci in sends:
            return False
        sends.add(ci)
        return True

    def port(ci, side):
        return cores[ci] - 1 if side == "L" else cores[ci] + 2

    if any(c[port(j, side)] < 3 for j in range(len(cores)) for side in ("L", "R")):
        return None

    def plan_long(seq, p, q):
        route = list(seq)
        mods = []
        forced = set()
        for side, e in enumerate((p, q)):
            if e is None:
                continue
            i, j = (seq[0], seq[1]) if side == 0 else (seq[-1], seq[-2])
            m, a = profile(c[i])
            if c[j] < 2 * m:
                return None
            mods.append((i, j, e, m, a))
            if not a:
                route.remove(i)
            elif c[j] < 2 * (m + a):
                forced.add(j)
        guarded = {j for i, j, e, m, a in mods}
        forced.update(x for x in route[1:-1] if x not in guarded and c[x] <= 3)
        stars = max_star_cover(route, forced)
        if stars is None:
            return None
        return ("long", seq, p, q, mods, stars)

    commands = []
    paid_marks = {}

    for gap_id, p, seq in [
        (-1, (0, "L"), list(range(port(0, "L"), -1, -1))),
        (len(cores) - 1, (len(cores) - 1, "R"), list(range(port(len(cores) - 1, "R"), n))),
    ]:
        if len(seq) == 1:
            continue
        d = c[seq[0]]
        if d <= 5 and not emit(p[0]):
            return None
        if len(seq) == 2:
            if c[seq[1]] < (3 if d <= 5 else 2):
                return None
            commands.append(("tail", gap_id, seq, p, d <= 5))
            if d >= 6:
                u, v = sorted(seq)
                paid_marks[gap_id] = (u, v)
        else:
            job = plan_long(seq, p, None)
            if job is None:
                return None
            commands.append(("long_tail", gap_id, job))

    for j in range(len(cores) - 1):
        p, q_end = (j, "R"), (j + 1, "L")
        seq = list(range(port(*p), port(*q_end) + 1))
        d, v = c[seq[0]], c[seq[-1]]
        if len(seq) == 1:
            if d < 9:
                return None
            continue
        if (d <= 5 and not emit(j)) or (v <= 5 and not emit(j + 1)):
            return None
        if len(seq) == 2:
            if d >= 6 and v >= 6:
                use = (6, 6)
                paid_marks[j] = (seq[0], seq[1])
            elif v >= 9:
                use = (3, 9)
            elif d >= 9:
                use = (9, 3)
            elif d >= 5 and v >= 8:
                if not emit(j + 1):
                    return None
                use = (5, 8)
            elif d >= 8 and v >= 5:
                if not emit(j):
                    return None
                use = (8, 5)
            else:
                return None
            commands.append(("two", j, seq, p, q_end, use))
        elif len(seq) == 3:
            def num(x):
                return 0 if x <= 4 else 1 if x == 5 else 2
            need = ((9, 9, 6), (9, 7, 4), (6, 4, 2))[num(d)][num(v)]
            if c[seq[1]] < need:
                return None
            commands.append(("three", j, seq, p, q_end, d, v, need == 9))
        else:
            job = plan_long(seq, p, q_end)
            if job is None:
                return None
            commands.append(("long_bridge", j, job))

    # Stage 4: rail formation & carrier pairing (including exterior 1-edge paid marks)
    nonrail_gaps = set()
    for cmd in commands:
        kind = cmd[0]
        if kind == "tail" and cmd[4]:
            nonrail_gaps.add(cmd[1])
        elif kind == "long_tail":
            nonrail_gaps.add(cmd[1])
        elif kind == "two" and cmd[5] != (6, 6):
            nonrail_gaps.add(cmd[1])
        elif kind in ("three", "long_bridge"):
            nonrail_gaps.add(cmd[1])

    mark_pairs = []
    waiting = None
    for g in range(-1, len(cores)):
        if g in nonrail_gaps:
            waiting = None
            continue
        if g in paid_marks:
            if waiting is None:
                waiting = g
            else:
                band = tuple(range(waiting + 1, g + 1))
                mark_pairs.append((waiting, g, band))
                waiting = None

    q_cnt = len(cores)
    t_cnt = (n - 1) - 3 * q_cnt
    b_cnt = 0
    for cmd in commands:
        kind = cmd[0]
        if kind == "tail":
            b_cnt += int(not cmd[4])
        elif kind == "two":
            b_cnt += int(cmd[5] == (6, 6))
        elif kind == "three":
            b_cnt += int(not cmd[7])
        elif kind in ("long_tail", "long_bridge"):
            b_cnt += len(cmd[2][5])
    b_cnt -= len(mark_pairs)

    # Stage 5: local 1-bit saving for the only two exceptional budgets (5,4) and (11,9)
    extra_saving = None
    if (t_cnt, b_cnt) in ((5, 4), (11, 9)):
        hard4_cmds = []
        hard3_cmds = []
        for idx_cmd, cmd in enumerate(commands):
            if cmd[0] in ("long_tail", "long_bridge"):
                seq = cmd[2][1]
                e_len = len(seq) - 1
                stars = cmd[2][5]
                if e_len == 4 and len(stars) == 3:
                    hard4_cmds.append((idx_cmd, cmd))
                elif e_len == 3 and len(stars) == 2:
                    hard3_cmds.append((idx_cmd, cmd))

        def find_rail_mark(core_idx, direction):
            if direction == "L":
                for g in range(core_idx - 1, -2, -1):
                    if g in nonrail_gaps:
                        return None
                    if g in paid_marks:
                        return g
            else:
                for g in range(core_idx, len(cores)):
                    if g in nonrail_gaps:
                        return None
                    if g in paid_marks:
                        return g
            return None

        if hard4_cmds:
            idx_cmd, cmd = hard4_cmds[0]
            kind, gap_id, job = cmd
            _, seq, p, q_end, mods, stars = job
            if kind == "long_tail":
                opp_dir = "R" if p[1] == "L" else "L"
                rm = find_rail_mark(p[0], opp_dir)
                assert rm is not None
                D, T, S, W, E = seq
                D_port, E_port = p, None
            else:
                rm_left = find_rail_mark(p[0], "L")
                rm_right = find_rail_mark(q_end[0], "R")
                if rm_left is not None:
                    D, T, S, W, E = seq
                    D_port, E_port, rm = p, q_end, rm_left
                else:
                    assert rm_right is not None
                    D, T, S, W, E = list(reversed(seq))
                    D_port, E_port, rm = q_end, p, rm_right

            assert c[S] == 3
            new_markers, new_stars, new_pair = [], [], None
            if c[T] >= 6:
                new_markers.append((D_port[0], D_port[1], T, False))
                new_stars.append((S, (T, W), None))
                if E_port is not None and c[E] == 5:
                    assert c[W] >= 6
                    new_markers.append((E_port[0], E_port[1], W, False))
                else:
                    new_stars.append((W, (E,), None))
            else:
                assert c[D] >= 6
                if rm < D_port[0]:
                    band = tuple(range(rm + 1, D_port[0] + 1))
                    new_pair = (rm, ("extra", D, T), band, "right")
                else:
                    band = tuple(range(D_port[0], rm + 1))
                    new_pair = (rm, ("extra", D, T), band, "left")
                new_stars.append((S, (T, W), None))
                if E_port is not None and c[E] == 5:
                    assert c[W] >= 6
                    new_markers.append((E_port[0], E_port[1], W, False))
                else:
                    new_stars.append((W, (E,), None))
            commands[idx_cmd] = ("saved_hard", gap_id, new_markers, new_stars, new_pair)
            extra_saving = ("hard4", gap_id)
        else:
            assert (t_cnt, b_cnt) == (5, 4) and len(hard3_cmds) == 1
            idx_cmd, cmd = hard3_cmds[0]
            kind, gap_id, job = cmd
            assert kind == "long_bridge"
            _, seq, p, q_end, mods, stars = job
            D, T, S, E = seq
            rm_L = find_rail_mark(p[0], "L")
            rm_R = find_rail_mark(q_end[0], "R")
            assert rm_L is not None and rm_R is not None
            assert c[D] >= 5 and c[E] >= 5
            new_markers, new_stars, new_pair = [], [], None
            if c[D] >= 6 and c[E] >= 6:
                if c[S] >= 4:
                    band = tuple(range(q_end[0], rm_R + 1))
                    new_pair = (rm_R, ("extra", E, S), band, "left")
                    new_stars.append((T, (D, S), None))
                else:
                    assert c[T] >= 4
                    band = tuple(range(rm_L + 1, p[0] + 1))
                    new_pair = (rm_L, ("extra", D, T), band, "right")
                    new_stars.append((S, (T, E), None))
            elif (c[D] == 5 and c[T] >= 6) or (c[E] == 5 and c[S] >= 6):
                if c[D] == 5 and c[T] >= 6:
                    fD, nT, nS, fE, pD, pE = D, T, S, E, p, q_end
                else:
                    fD, nT, nS, fE, pD, pE = E, S, T, D, q_end, p
                new_markers.append((pD[0], pD[1], nT, False))
                if c[fE] >= 6:
                    new_stars.append((nS, (nT, fE), None))
                else:
                    assert c[fE] == 5 and c[nS] >= 4
                    new_markers.append((pE[0], pE[1], nS, True))
                    new_stars.append((nS, (nT, fE), (fE, pE[0], 0 if pE[1] == "L" else 1)))
            else:
                if c[D] == 5 and c[T] <= 5:
                    fD, nT, nS, fE, pD, pE, rm_E, side_E = D, T, S, E, p, q_end, rm_R, "left"
                    band = tuple(range(q_end[0], rm_R + 1))
                else:
                    assert c[E] == 5 and c[S] <= 5
                    fD, nT, nS, fE, pD, pE, rm_E, side_E = E, S, T, D, q_end, p, rm_L, "right"
                    band = tuple(range(rm_L + 1, p[0] + 1))
                assert c[fE] >= 6 and c[nS] >= 4
                new_markers.append((pD[0], pD[1], nT, True))
                new_stars.append((nT, (fD, nS), (fD, pD[0], 0 if pD[1] == "L" else 1)))
                new_pair = (rm_E, ("extra", fE, nS), band, side_E)
            commands[idx_cmd] = ("saved_hard", gap_id, new_markers, new_stars, new_pair)
            extra_saving = ("hard3", gap_id)

    return ("body", n, cores, commands, mark_pairs, paid_marks, extra_saving)


def plan_cost(plan):
    typ = plan[0]
    if typ == "unit":
        return 1
    if typ == "split":
        _, q, _, left, right = plan
        return (2 if q == 2 else 6) * plan_cost(left) * plan_cost(right)
    if len(plan) == 5:
        _, _, _, jobs, _ = plan
        return 2 ** len(jobs[0][1])
    _, n, cores, commands, mark_pairs, paid_marks, extra_saving = plan
    bits = 0
    for cmd in commands:
        kind = cmd[0]
        if kind == "tail":
            bits += int(not cmd[4])
        elif kind == "two":
            bits += int(cmd[5] == (6, 6))
        elif kind == "three":
            bits += int(not cmd[7])
        elif kind in ("long_tail", "long_bridge"):
            bits += len(cmd[2][5])
        elif kind == "saved_hard":
            bits += len(cmd[3])
    bits -= len(mark_pairs)
    return (6 ** len(cores)) * (2 ** bits)


def verify_no_double_send(plan):
    if plan[0] == "split":
        verify_no_double_send(plan[3])
        verify_no_double_send(plan[4])
        return
    if plan[0] != "body" or len(plan) != 7:
        return
    _, n, cores, commands, mark_pairs, paid_marks, extra_saving = plan
    emitted = {i: set() for i in range(len(cores))}
    for cmd in commands:
        kind = cmd[0]
        if kind == "tail" and cmd[4]:
            emitted[cmd[3][0]].add(cmd[3][1])
        elif kind == "two":
            _, _, _, p, q_end, use = cmd
            if use == (3, 9):
                emitted[p[0]].add("R")
            elif use == (9, 3):
                emitted[q_end[0]].add("L")
            elif use in ((5, 8), (8, 5)):
                emitted[p[0]].add("R")
                emitted[q_end[0]].add("L")
        elif kind == "three":
            _, _, _, p, q_end, d_c, v_c, classic = cmd
            if d_c <= 5 or classic:
                emitted[p[0]].add("R")
            if v_c <= 5 or classic:
                emitted[q_end[0]].add("L")
        elif kind in ("long_tail", "long_bridge"):
            for i_v, j_v, e_port, m_c, a_c in cmd[2][4]:
                if m_c >= 2:
                    emitted[e_port[0]].add(e_port[1])
        elif kind == "saved_hard":
            for ci, side, _, _ in cmd[2]:
                emitted[ci].add(side)

    band_cores = set()
    for _, _, band in mark_pairs:
        band_cores.update(band)
    for cmd in commands:
        if cmd[0] == "saved_hard" and cmd[4] is not None:
            band_cores.update(cmd[4][2])
    for ci, dirs in emitted.items():
        assert len(dirs) <= 1, f"Core {ci} emits in both directions: {dirs}"
        if ci in band_cores:
            assert len(dirs) == 0, f"Carrier-band internal core {ci} emits marker: {dirs}"


def emit_rows(plan, s):
    typ = plan[0]
    if typ == "unit":
        yield (0,)
        return
    if typ == "split":
        _, q, _, left, right = plan
        for U in emit_rows(left, s):
            for V in emit_rows(right, s):
                if q == 2:
                    for K in (0, 1):
                        yield (*U[:-1], (U[-1], K), K ^ s, (V[0], K), *V[1:])
                else:
                    for x, y, z in PS:
                        center = (x, y, y) if s == 0 else (y, y, z)
                        yield (*U[:-1], (U[-1], x), *center, (V[0], z), *V[1:])
        return
    if len(plan) == 5:
        _, n, _, jobs, _ = plan
        stars = jobs[0][1]
        for tape in product((0, 1), repeat=len(stars)):
            out = [[] for _ in range(n)]
            for item, R in zip(stars, tape):
                center, *leaves = item
                out[center].append(R)
                for lv in leaves:
                    out[lv].append(R ^ s)
            yield tuple(tuple(f) for f in out)
        return

    _, n, cores, commands, mark_pairs, paid_marks, extra_saving = plan
    slave_marks = {gb: (ga, band) for ga, gb, band in mark_pairs}
    master_marks = [g for g in sorted(paid_marks) if g not in slave_marks]
    other_bits = 0
    for cmd in commands:
        kind = cmd[0]
        if kind == "three":
            other_bits += int(not cmd[7])
        elif kind in ("long_tail", "long_bridge"):
            other_bits += len(cmd[2][5])
        elif kind == "saved_hard":
            other_bits += len(cmd[3])

    total_bits = len(master_marks) + other_bits
    for perms in product(PS, repeat=len(cores)):
        parities = [perm_parity(p) for p in perms]

        def port_type(e):
            j, side = e
            return perms[j][0 if side == "L" else 1]

        def miss(e):
            j, side = e
            return missing_color(perms[j], s, side)

        for tape in product((0, 1), repeat=total_bits):
            bits = iter(tape)
            out = [[] for _ in range(n)]
            for ci, p0 in zip(cores, perms):
                for k, x in enumerate(core_row(s, p0)):
                    out[ci - 1 + k].append(x)

            mark_left_bit = {g: next(bits) for g in master_marks}
            for gb, (ga, band) in slave_marks.items():
                e_par = sum(parities[k] for k in band) & 1
                mark_left_bit[gb] = mark_left_bit[ga] ^ s ^ e_par

            for cmd in commands:
                kind = cmd[0]
                if kind == "tail":
                    _, gap_id, seq, p, small = cmd
                    g_v, t_v = seq
                    if small:
                        out[t_v].append(miss(p))
                    else:
                        u, v = paid_marks[gap_id]
                        K = mark_left_bit[gap_id]
                        out[u].append(K)
                        out[v].append(K ^ s)
                elif kind == "two":
                    _, gap_id, seq, p, q_end, use = cmd
                    g_v, h_v = seq
                    if use == (6, 6):
                        K = mark_left_bit[gap_id]
                        out[g_v].append(K)
                        out[h_v].append(K ^ s)
                    else:
                        d_val, r_val = bridge2_vals(use, perms[p[0]], perms[q_end[0]], s, 0)
                        for idx_v, f_val in [(g_v, d_val), (h_v, r_val)]:
                            if isinstance(f_val, tuple):
                                out[idx_v].extend(f_val[1:])
                elif kind == "three":
                    _, gap_id, seq, p, q_end, d_c, v_c, classic = cmd
                    g_v, t_v, h_v = seq
                    R = 0 if classic else next(bits)
                    D_val, M_val, V_val = bridge3_vals(d_c, v_c, perms[p[0]], perms[q_end[0]], s, R, classic)
                    out[t_v].append(M_val)
                    for idx_v, f_val in [(g_v, D_val), (h_v, V_val)]:
                        if isinstance(f_val, tuple):
                            out[idx_v].extend(f_val[1:])
                elif kind in ("long_tail", "long_bridge"):
                    _, gap_id, (_, seq, p, q_end, mods, stars) = cmd
                    skip = set()
                    for i_v, j_v, e_port, m_c, a_c in mods:
                        val = miss(e_port)
                        if m_c == 3:
                            out[j_v].append(val)
                        elif m_c == 2:
                            out[j_v].append(val == 0)
                            if port_type(e_port) == 0:
                                skip.add((i_v, j_v))
                            if val == 0:
                                skip.add((j_v, i_v))
                    for item in stars:
                        center, *leaves = item
                        R = next(bits)
                        if any((center, lv) not in skip for lv in leaves):
                            out[center].append(R)
                        for lv in leaves:
                            if (lv, center) not in skip:
                                out[lv].append(R ^ s)
                elif kind == "saved_hard":
                    _, gap_id, new_markers, new_stars, new_pair = cmd
                    for ci, side, v_target, thin in new_markers:
                        m_val = missing_color(perms[ci], s, side)
                        out[v_target].append(int(m_val == 0) if thin else m_val)
                    if new_pair is not None:
                        rm_gap, (_, core_flank_v, leaf_v), band, side_dir = new_pair
                        e_par = sum(parities[k] for k in band) & 1
                        K_rm = mark_left_bit[rm_gap]
                        if side_dir == "right":
                            out[core_flank_v].append(K_rm ^ s ^ e_par)
                            out[leaf_v].append(K_rm ^ e_par)
                        else:
                            out[leaf_v].append(K_rm ^ s ^ e_par)
                            out[core_flank_v].append(K_rm ^ e_par)
                    for center, leaves, skip_info in new_stars:
                        w = next(bits)
                        out[center].append(w)
                        for lv in leaves:
                            if skip_info is not None and lv == skip_info[0]:
                                ci_s, pos_s = skip_info[1], skip_info[2]
                                if perms[ci_s][pos_s] == 0:
                                    continue
                            out[lv].append(w ^ s)
            assert next(bits, None) is None
            yield tuple(tuple(f) for f in out)


def mis_path(n):
    if n == 1:
        return [(0,)]
    out = []

    def rec(cur):
        last = cur[-1]
        if last >= n - 2:
            out.append(tuple(cur))
        for step in (2, 3):
            if last + step < n:
                rec(cur + [last + step])

    rec([0])
    rec([1])
    return out


def audit_table(c):
    plan = build_unified_plan(c)
    assert plan is not None, c
    verify_no_double_send(plan)
    N = plan_cost(plan)
    assert N <= M_bound(len(c)), (c, N, M_bound(len(c)))
    T = [list(emit_rows(plan, s)) for s in (0, 1)]
    assert len(T[0]) == len(T[1]) == N
    widths = tuple(len({r[i] for Z in T for r in Z}) for i in range(len(c)))
    assert all(w <= cap for w, cap in zip(widths, c)), (c, widths)
    for i in range(len(c) - 1):
        assert {(r[i], r[i + 1]) for r in T[0]}.isdisjoint({(r[i], r[i + 1]) for r in T[1]}), (c, i)
    mis_list = mis_path(len(c))
    for S in mis_list:
        assert Counter(tuple(r[i] for i in S) for r in T[0]) == Counter(tuple(r[i] for i in S) for r in T[1]), (c, S)
    return N, widths, len(mis_list), plan[-1] if plan[0] == "body" and len(plan) == 7 else None


def main():
    # 1. Exhaustive n=1..7, caps 2..6
    small_ok = 0
    for n in range(1, 8):
        for c in product(range(2, 7), repeat=n):
            p = build_unified_plan(c)
            if p is not None:
                verify_no_double_send(p)
                assert plan_cost(p) <= M_bound(n)
                small_ok += 1
    print(f"1. Exhaustive n=1..7 caps 2..6: {small_ok} feasible vectors PASS")

    # 2. Random stress up to n=100 + brute-force table audit on 150 small random feasible vectors
    rng = random.Random(998244353)
    rand_ok = 0
    rand_audited = 0
    for _ in range(30000):
        n = rng.randint(2, 100)
        c = tuple(rng.choice((2, 3, 3, 3, 4, 5, 5, 6, 6, 7, 8, 9, 10)) for _ in range(n))
        p = build_unified_plan(c)
        if p is not None:
            verify_no_double_send(p)
            N = plan_cost(p)
            assert N <= M_bound(n)
            rand_ok += 1
            if n <= 10 and N <= 256 and rand_audited < 150:
                audit_table(c)
                rand_audited += 1
    print(f"2. Random n=2..100: {rand_ok} feasible vectors & {rand_audited} brute-force tables PASS")

    # 3. All critical (5,4) and non-mandatory e=4 branches + reflections (38 brute-force tables)
    critical = [
        (2, 6, 3, 3, 6, 4, 4, 4, 2),
        (2, 6, 3, 3, 5, 4, 4, 4, 2),
        (2, 6, 3, 3, 6, 4, 3, 4, 2),
        (2, 6, 3, 3, 6, 6, 3, 4, 2),
        (2, 6, 3, 3, 5, 6, 3, 4, 2),
        (2, 6, 3, 3, 9, 3, 3, 6, 4, 3, 4, 2),
        (2, 6, 3, 3, 9, 3, 3, 6, 6, 3, 4, 2),
        (2, 6, 3, 3, 9, 3, 3, 5, 6, 3, 4, 2),
        (2, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 3),
        (2, 6, 3, 3, 6, 6, 3, 4, 6, 3, 3, 3),
        (2, 6, 3, 3, 6, 4, 3, 6, 5, 3, 3, 3),
        (2, 6, 3, 3, 5, 6, 3, 6, 5, 3, 3, 3),
        (3, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 3),
        (2, 6, 3, 3, 6, 3, 4, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 6, 4, 3, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 5, 6, 3, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 5, 6, 4, 5, 3, 3, 6, 2),
        (2, 6, 3, 3, 5, 4, 4, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 6, 4, 4, 5, 3, 3, 6, 2),
    ]
    cnt = 0
    for base_c in critical:
        for c in (base_c, base_c[::-1]):
            audit_table(c)
            cnt += 1
    print(f"3. Critical (5,4) & non-mandatory e=4 branches (+reflections): {cnt} brute-force tables PASS")

    # 4. Type A (11,9) cases (+reflections)
    type_a = [
        (2, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 6, 6, 3, 4, 6, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 5, 6, 3, 6, 5, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 2),
        (2, 6, 3, 3, 6, 4, 3, 6, 5, 3, 3, 6, 6, 3, 3, 6, 5, 6, 3, 6, 3, 3, 6, 2),
        (3, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 6, 3, 3, 6, 4, 3, 4, 6, 3, 3, 6, 6, 3, 3, 3),
    ]
    for base_c in type_a:
        for c in (base_c, base_c[::-1]):
            p = build_unified_plan(c)
            assert p is not None
            verify_no_double_send(p)
            assert plan_cost(p) <= M_bound(len(c))
    print(f"4. Type A (11,9) cases (+reflections): {2 * len(type_a)} plans verified PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain active.")
    main()
