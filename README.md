# Bounded-capacity secret sharing on paths: sharp locality and exact worst-case dealer randomness

**Author** Keita Yamamoto · **Status** Preprint, not peer reviewed · 17 December 2026

> This work has been submitted to the IEEE for possible publication. Copyright may be transferred without notice, after which this version may no longer be accessible.

Read the [paper (PDF)](paper/main.pdf) or see the [LaTeX source](paper/main.tex).

**DOI (preprint v1.1.0):** [10.5281/zenodo.25319659](https://doi.org/10.5281/zenodo.25319659).

## In plain words

Imagine people standing in a line, each holding a share of a secret bit. Any two neighbors can recover the bit, but any group with no neighboring pair learns nothing, even if its members pool their shares. If each person can hold only a limited number of different share values, when is such a scheme possible, and how much randomness might the dealer need?

## Results

- **Existence and sharp locality.** A capacity sequence is feasible if and only if all its contiguous windows of at most 12 vertices are feasible. The window size 12 is best possible. Clipping each capacity at 9 preserves feasibility, and the clipping threshold is also sharp.
- **Exact worst-case dealer randomness.** Over feasible capacity sequences on an $n$-vertex path, the largest minimum uniform tape count is $6^r$ for $n=3r+1$ and $2\cdot 6^r$ for $n=3r+2$ or $3r+3$. The same extremal sequences attain the corresponding worst-case entropy for every Rényi order. This is a worst-case result, not a formula for the minimum at each individual sequence.

- **Exact instance costs.** For specified families of ternary core chains, both the minimum uniform tape count and the Rényi costs are exact, and the general construction can use exponentially more tapes than necessary. In the eight-vertex two-core family, raising the facing capacities from `(6,6)` to `(6,7)` reduces the minimum from 72 tapes to 36. For chains with shared flanks and direct facing pairs `(6,6)` and `(9,9)`, the exact cost is $6^r 2^\nu$ tapes, where $r$ is the number of cores and $\nu$ is the maximum number of `(6,6)` joins that share no train after contracting each shared train.

## Verification

The general proofs are in the manuscript. The Python scripts replay selected constructions and finite searches and compare feasibility planners. The Lean file checks the integer arithmetic of the upper bound, not the full classification. Two additional constructions are described in the [optional examples](support/OPTIONAL_CONSTRUCTION_EXAMPLES.md).

## AI use

OpenAI Dot and Astra agents contributed to the mathematical exploration, proof development, literature research, manuscript preparation, and reproduction code. Codex, Claude Code, and Antigravity Gemini provided separate informal critiques of earlier drafts. The manuscript's AI-use statement describes these roles. These checks are not journal peer review.

## Files and citation

- [Reproduction instructions](REPRODUCE.md) and [SHA-256 manifest](SHA256SUMS).
- [Citation metadata](CITATION.cff) and [license](LICENSE). The manuscript and documentation are CC BY 4.0; the Python and Lean code is MIT.
- [GitHub release v1.1.0 (completed preprint)](https://github.com/family36/secret-sharing-on-paths/releases/tag/v1.1.0).
- [GitHub release v1.0.0 (original snapshot)](https://github.com/family36/secret-sharing-on-paths/releases/tag/v1.0.0).
