STATUS: SOLVED

**Lane 01 — affirmative.** Every positively weighted directed planar
graph with `n` vertices admits exactly two DAGs with Steiner vertices
allowed and `O(n log^3(2+n))` total edges and vertices. The pointwise
minimum of their terminal distances equals the input distance for
every ordered pair. This includes preserving nonreachability in both
DAGs. The result meets the stated `n^(1+o(1))` budget; the optimal
universal extra-edge bound is not claimed.

**Source:** Bhore, Chang, Conroy, Filtser, Oh, Wein, and Zheng,
[*DAG Covers for Structured Graphs: The Steiner Point Effect*](https://doi.org/10.4230/LIPIcs.ESA.2026.94),
ESA 2026, LIPIcs 388, 94:1–94:18, §7, item 4, “Exact planar DAG covers”;
[arXiv:2604.04186v2](https://arxiv.org/abs/2604.04186v2), §6, item 4.
The source and repository checks found no earlier matching solution
or collision as of 2026-12-15 UTC; see [NOTES.md](NOTES.md).

**Suggested GitHub slug:** `zianyan233/exact-planar-dag-covers`.

**Proof and checks:** [compiled paper](paper/main.pdf), [TeX](paper/main.tex),
[line-referenced adversarial audit](REVIEW.md).
The exact Python run passed nine complete cover instances and two
additional facial cases (both directions); it compares to Floyd–Warshall
using rational arithmetic and checks each constructed DAG's acyclicity.
[Verification log](verification/verify.log).

**Lean audit:** Lean 4.36.0 + pinned Mathlib, zero errors and no `sorry`.
`#print axioms` for ten core lemmas shows only `propext`,
`Classical.choice`, and `Quot.sound` (or subsets). It checks weighted
composition, exactness and domination under the network hypotheses,
normalization and pruning; it does not formalize the geometric separator
theorem or the asymptotic size bound. [Lean log](lean/build.log).

**Reproduce from the working-tree root:**

```bash
set -o pipefail
python3 verification/verify.py | tee verification/verify.log
bash verification/check_lean.sh --fetch 2>&1 | tee lean/build.log
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

For cached Lean dependencies, omit `--fetch`. The Lean command uses
the shared atomic build lock. The paper compiled cleanly under TeX Live
2026 (7 pages); all pages were rendered and inspected.

No push, repository creation, or email was performed.
