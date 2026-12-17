"""Bounded exact search, separate from the row constructors.

Requires ortools==9.15.6755. Negative results apply only to tested budgets.
For each free decoder, counts of complete rows are integer multiplicities.
"""
from itertools import product

import ortools
from ortools.sat.python import cp_model

from replay_independent_revision import independent_sets


def solve(cap, tapes):
    n = len(cap)
    if min(cap) == 0:
        return "INFEASIBLE"
    full_rows = list(product(*(range(c) for c in cap)))
    model = cp_model.CpModel()
    counts = [[model.new_int_var(0, tapes, f"n{s}_{i}") for i in range(len(full_rows))]
              for s in range(2)]
    for cs in counts:
        model.add(sum(cs) == tapes)
    # Relabel the symbols at each vertex so a positive secret-zero row is all zero.
    model.add(counts[0][0] >= 1)
    for i in range(n - 1):
        decode = {(u, v): model.new_bool_var(f"d{i}_{u}_{v}")
                  for u in range(cap[i]) for v in range(cap[i + 1])}
        for j, row in enumerate(full_rows):
            bit = decode[row[i], row[i + 1]]
            model.add(counts[0][j] == 0).only_enforce_if(bit)
            model.add(counts[1][j] == 0).only_enforce_if(bit.Not())
    observations = [set(o) for o in independent_sets(n)]
    maximal = [sorted(o) for o in observations if not any(o < p for p in observations)]
    for o in maximal:
        buckets = {}
        for i, row in enumerate(full_rows):
            view = tuple(row[j] for j in o)
            buckets.setdefault(view, []).append(i)
        for ids in buckets.values():
            model.add(sum(counts[0][i] for i in ids) == sum(counts[1][i] for i in ids))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 20261217
    solver.parameters.max_time_in_seconds = 15
    status = solver.solve(model)
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        return "FEASIBLE"
    if status == cp_model.INFEASIBLE:
        return "INFEASIBLE"
    return solver.status_name(status)


def expected(cap):
    n = len(cap)
    if n == 1:
        return 1 if cap[0] >= 1 else None
    if min(cap) < 2:
        return None
    if n < 4:
        return 2
    if cap[1] >= 4 or cap[2] >= 4:
        return 4
    return 6 if min(cap) >= 3 else None


def main():
    # Exact bounded feasibility by an independent encoding; expected() is only
    # a comparator specialized to this finite test set, never a solver filter.
    words = [w for n in range(1, 5) for w in product(range(4), repeat=n)]
    words += [(3, 3, 3, 4), (3, 3, 4, 3)]
    outcomes = {}
    checks = 0
    for cap in words:
        upper = (1, 2, 2, 6)[len(cap) - 1]
        actual = None
        for tapes in range(1, upper + 1):
            status = solve(cap, tapes)
            checks += 1
            assert status in {"FEASIBLE", "INFEASIBLE"}, (cap, tapes, status)
            if status == "FEASIBLE":
                actual = tapes
                break
        assert actual == expected(cap), (cap, actual, expected(cap))
        outcomes[actual] = outcomes.get(actual, 0) + 1
    print(f"OR-Tools {ortools.__version__}; {len(words)} words; {checks} budget checks: PASS")
    print(f"Bounded minima (None means no solution within tested budget): {outcomes}")


if __name__ == "__main__":
    main()
