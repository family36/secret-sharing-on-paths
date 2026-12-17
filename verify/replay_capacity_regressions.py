"""Finite regression checks for the revised manuscript (not a proof)."""
from collections import Counter
from itertools import chain, product
from pathlib import Path
import ast
import random
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
LEGACY = ROOT / "support/research/obstruction/binary_paths.py"
UNIFIED = ROOT / "support/audit-ii/free_path_upper_bound_unified.py"
D = runpy.run_path(str(LEGACY))
U = runpy.run_path(str(UNIFIED))
SEED = 20261217

def tests():
    legacy = D["plan"]
    window = D["local_feasible"]
    make = U["build_unified_plan"]
    rng = random.Random(SEED)
    small = chain.from_iterable(product(range(10), repeat=k) for k in range(1, 6))
    long = (tuple(rng.choice((2,3,3,3,4,5,6,7,8,9,10,20))
                  for _ in range(rng.randrange(6, 101))) for _ in range(35000))
    seen = set()
    count = 0
    for c in chain(small, long):
        x = make(c)
        assert (x is not None) == (legacy(c) is not None) == window(c), c
        seen.add(c)
        count += 1
    assert count == 146110
    print(f"seed={SEED}; {count} executions, {len(seen)} distinct capacity words: PASS", flush=True)

    c = (3,4,3,3,6,9,6,3,3,3)
    assert U["plan_cost"](make(c)) == 72
    assert len(U["mis_path"](len(c))) == 16
    U["audit_table"](c)
    # Erroneous variant: both missing colors of the left core become
    # visible at physical positions 1 and 6, one in each chosen padless tail.
    miss = U["missing_color"]
    counts = tuple(sum(miss(a,s,"L") == miss(a,s,"R")
                       for a,b in product(U["PS"],repeat=2)) for s in (0,1))
    assert counts == (36,0), counts
    print("3-site bridge: correct table passes 16 maximal views; wrong branch leaks (36 vs 0)", flush=True)

    star = (2,4,2)
    assert U["plan_cost"](make(star)) == 2
    U["audit_table"](star)
    print("coreless star: 2 tapes; PASS", flush=True)

    tests_ast = ast.parse(UNIFIED.read_text(encoding="utf-8-sig"))
    tables = {s.targets[0].id: ast.literal_eval(s.value)
              for f in tests_ast.body if isinstance(f, ast.FunctionDef) and f.name == "main"
              for s in f.body if isinstance(s, ast.Assign) and isinstance(s.targets[0], ast.Name)
              and s.targets[0].id in {"critical","type_a"}}
    reflect = lambda cases: [c for b in cases for c in (b,b[::-1])]
    critical = reflect(tables["critical"])
    assert (len(critical),len(set(critical))) == (38,34)
    assert len(reflect(tables["type_a"])) == 10
    hit = []
    for c in reflect(tables["type_a"]):
        pp = make(c)
        U["verify_no_double_send"](pp)
        assert U["plan_cost"](pp) <= U["M_bound"](len(c))
        if pp[-1] is not None:
            hit.append(len(c))
    assert Counter(hit) == {24:6,30:2}
    print("38 specified full-table calls, 34 distinct; 10 type-A-targeted plans, 8 triggered", flush=True)

    for r in range(2, 10):
        c = (3,3,3,9) + (9,3,3,9) * (r - 2) + (9,3,3,3)
        plan = make(c)
        assert plan is not None and U["plan_cost"](plan) == 6**r * 2**(r//2), r
    print("Core-chain gap formula: planner counts for r=2..9 PASS", flush=True)

    # Application-scope regression: do not use either recursive full-row
    # witness generator to decide structural feasibility on long inputs.
    long2 = (2,) + (4,2)*1000
    assert len(long2) == 2001 and window(long2)
    print("2001 vertices: fixed-window decision passes without deep plan recursion", flush=True)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    tests()
