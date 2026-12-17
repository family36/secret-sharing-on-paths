# Reproduction

Run the following from the repository root with Python 3.10 or newer and assertions enabled:

```sh
python -E -B -X utf8 verify/replay_independent_revision.py
python -E -B -X utf8 verify/replay_capacity_regressions.py
python -E -B -X utf8 support/audit-ii/free_path_upper_bound_unified.py
```

The finite checks cover exact edge recovery and joint secrecy for selected explicit tables (including the tight and soft two-core joins and all 11 directed layouts with two or three cores; their tape counts are asserted), all 40 shared/tight/wide layouts with one through four cores (2,039 maximal independent views in total), the 12-vertex obstruction and selected regressions, and agreement of three planners on 146,110 capacity inputs. The planners share mathematical ingredients, and their agreement is not an independent proof on every input. The regression also checks the general construction's plan costs for the exponential-gap family at two through nine cores, without materializing the large tables. For all maximum matchings of the 40 layouts, the replay checks the actual prefix-conditioned histograms (11,684 positive conditioning cells, counted per tile, prefix value and secret) and the final uniform projection. A separate tight/wide geometry check runs through eleven cores without building larger tables. These finite tests verify explicit constructions and observation geometry, not the general lower bound.

Direct sharpness check for the 12-vertex feasibility window:

```sh
python -E -B -X utf8 support/research/obstruction/binary_paths.py
python -E -B -X utf8 support/research/obstruction/binary_paths.py --witness 3 3 3 5 8 3 3 8 5 3 3 3
```

The first command checks the decision criterion on all 77 proper nonempty interval occurrences of the obstruction and directly replays 144-tape schemes for both 11-vertex windows. The second reports the full 12-vertex interval as the shortest forbidden window.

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
