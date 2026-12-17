# Reproduction

Run the following from the repository root with Python 3.10 or newer and assertions enabled:

```sh
python -E -B -X utf8 verify/replay_independent_revision.py
python -E -B -X utf8 verify/replay_capacity_regressions.py
python -E -B -X utf8 support/audit-ii/free_path_upper_bound_unified.py
```

The finite checks cover exact edge recovery and joint secrecy for selected explicit tables, the 12-vertex obstruction and selected regressions, and agreement of three planners on 146,110 capacity inputs. The planners share mathematical ingredients, and their agreement is not an independent proof on every input.

Optional bounded search (OR-Tools 9.15.6755, in a separate Python environment):

```sh
python -m pip install ortools==9.15.6755
python -B -X utf8 verify/bounded_uniform_search.py
```

This checks 342 small capacity words and 1,710 budget queries. Infeasibility in this test is only within its recorded uniform tape budgets.

Optional integer arithmetic check:

```sh
lean +leanprover/lean4:v4.36.0 support/research/phase19/FREE_PATH_GROWTH_ARITHMETIC.lean
```

This formalizes the integer step, conditional on the combinatorial constructions and their two savings. It does not formalize the full theorem.

Build the PDF from paper/ by running pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex until references stabilize.
