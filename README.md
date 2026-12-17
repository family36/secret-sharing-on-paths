# Bounded-capacity secret sharing on paths: sharp locality and exact worst-case dealer randomness

**Keita Yamamoto** · 17 December 2026 · Preprint, not peer reviewed

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Reproduction instructions](REPRODUCE.md)

The paper studies perfect sharing of one bit on a path when each vertex has a separately prescribed finite share alphabet. Every edge recovers the bit, and every independent set must jointly hide it.

- **Feasibility.** Checking contiguous windows of at most twelve vertices suffices, and the bound is sharp. Capacity clipping at nine also preserves feasibility and is sharp.
- **Extremal randomness.** Among feasible capacity words on a path of length $n$ (here $n$ counts vertices), the largest minimum uniform tape count is $6^r$ at $n=3r+1$ and $2\cdot6^r$ at $n=3r+2$ or $3r+3$. The same words attain the logarithmic worst-case value for every Rényi order. This does not determine the optimum for each capacity word.

The manuscript contains the general proofs. Python replays check selected constructions, finite exact searches, and consistency of feasibility planners. The Lean file verifies only the final integer arithmetic of the upper bound.

See [optional construction examples](support/OPTIONAL_CONSTRUCTION_EXAMPLES.md) for two examples not needed in the main proof. See the manuscript's AI-use statement for the roles of research and critique tools, and [CITATION.cff](CITATION.cff) to cite this preprint. No journal acceptance or DOI is claimed.
