# Two Near-Linear DAGs Preserve Directed Planar Distances Exactly

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25221979.svg)](https://doi.org/10.5281/zenodo.25221979) · [Version 1.0.0](https://github.com/zianyan233/exact-planar-dag-covers/releases/tag/v1.0.0)

Every positively weighted directed planar graph on n vertices has a pair of Steiner DAGs with O(n log(2+n)) total edges and O(n) total vertices. Both dominate the original distances, and the smaller distance is exact for every ordered terminal pair, including unreachable pairs.

**Problem Source:** Bhore, Chang, Conroy, Filtser, Oh, Wein and Zheng, [ESA 2026 §7, item 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.94/LIPIcs.ESA.2026.94.html#S7). This answers the near-linear existence subquestion. The optimal universal planar edge bound is not determined, and the constructed DAGs are not claimed planar.

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact verifier](verification/verify.py) · [Lean axioms](lean/axioms.log)

The construction uses two weighted separators per region. Boundary vertices are inherited, so a shortest path that leaves an ancestor region can still be routed exactly through an ordered sibling bridge. A previous provisional draft on this repository used an O(n log³(2+n)) bound with a different construction.

## Reproduce
```sh
python3 -I -B verification/verify.py
(cd lean && lake exe cache get)
bash verification/check-lean.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The exact checks cover 3,087,966 ordered terminal pairs in 73,896 constructed DAGs. Lean 4.33.1 checks the abstract inherited-port construction, exact route composition and finite charging inequalities. The planar separator theorem and its geometric instantiation are established or cited in the paper, not formalized here.

Yuanhongde Wang, [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481). MIT license. AI assisted the research, writing and verification. The review was independent of the drafting work but not external peer review.
