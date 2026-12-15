# Two Near-Linear DAGs Preserve Directed Planar Distances Exactly

Every positively weighted directed planar graph on `n` vertices admits
two Steiner DAGs with `O(n log^3(2+n))` total vertices and edges. For
every ordered pair of original vertices, the smaller of the two DAG
distances is exactly its original distance, including infinity for
unreachable pairs. Neither DAG contracts a distance.

This answers the `n^(1+o(1))` existence question in §7, item 4 of
Bhore et al., [*DAG Covers for Structured Graphs: The Steiner Point
Effect*](https://doi.org/10.4230/LIPIcs.ESA.2026.94), ESA 2026
([arXiv v2](https://arxiv.org/html/2604.04186v2), §6, item 4).
It does not determine the optimal universal extra-edge bound.

The construction compresses exact cofacial distances into a DAG by
sharing the immutable nodes of a persistent Euler-tour sequence.
Sibling regions connect these access networks using exact global
boundary distances. Opposite terminal orders give two acyclic covers.

- [Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
- [Source and deduplication notes](NOTES.md) · [Referee audit](REVIEW.md)
- [Exact verification log](verification/verify.log) · [Lean build and axiom audit](lean/build.log)

## Reproduce

From the repository root:

```bash
set -o pipefail
python3 verification/verify.py | tee verification/verify.log
bash verification/check_lean.sh --fetch 2>&1 | tee lean/build.log
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

The Python checks use only the standard library and exact fractions
and integers. The Lean project pins Lean 4.36.0 and Mathlib; omit
`--fetch` to reuse dependencies and Mathlib build artifacts. The
script uses the shared atomic build lock in `/tmp`. The audit covers
the core weighted-walk and normalization lemmas, not a formalization
of the full planar theorem. Audited lemmas use no nonstandard axioms.

Author: Yuanhongde Wang (`zianyan233`). License: MIT.
