# Lane 01 — source and deduplication record

## Exact question

Sujoy Bhore, Hsien-Chih Chang, Jonathan Conroy, Arnold Filtser, Eunjin Oh,
Nicole Wein, and Da Wei Zheng, [*DAG Covers for Structured Graphs: The
Steiner Point Effect*](https://doi.org/10.4230/LIPIcs.ESA.2026.94), ESA
2026, LIPIcs 388, 94:1–94:18. [Proceedings full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.94/LIPIcs.ESA.2026.94.html),
§7, item 4 (heading “Exact planar DAG covers”), asks about the minimum
universal extra-edge budget, with this explicit threshold question:

> Whether there is a Steiner `(1,2,n^{1+o(1)})`-DAG cover for planar digraphs is also an interesting question.

[arXiv:2604.04186v2](https://arxiv.org/html/2604.04186v2), revised 28
August 2026, has the same item in §6 because the versions number the
sections differently.

- **Input:** finite directed planar graphs with positive real arc
  weights (proceedings §§1.2, 3); there is no unweighted restriction.
  The cover DAGs are not required to be planar (this is a separate
  question in §7, item 2).
- **DAG cover:** for all original ordered pairs, both DAG distance
  functions dominate the input distance; for each reachable ordered
  pair the minimum is at most stretch times that distance. At stretch
  one the minimum is equal to the input distance. For an unreachable
  pair both distances must be infinite.
- **Steiner:** the cover may use non-input vertices. The original
  vertices remain identified terminals, not merely sets of projected
  copies. The budget is the cardinality of the union of additional
  arcs outside the input arc set, not the number of terminal pairs.
  The proceedings' own gadgets use zero-weight arcs.
- **Near-linear:** the explicit question uses `n^(1+o(1))`. The
  proceedings use soft-O to hide polylogarithmic factors. The theorem
  here establishes the stronger `O(n log^3(2+n))` bound on the sum of
  **all** cover vertices and edges, counting both DAGs separately.
  It does not establish an optimal asymptotic value of the minimum
  universal budget.

## Search before the construction

Read the official proceedings and arXiv v2. Searched the title,
arXiv identifier, item heading, and combinations of “Steiner DAG
cover”, “planar”, and “exact”, including date-bounded searches for
2026 literature and GitHub. No prior resolution was found in the sources
available as of 2026-12-15 UTC; this is a search result, not a proof of
absence. The remainder of December was future at the time of checking.

Related primary sources that do not settle the question:

- [DAG Projections: Reducing Distance and Flow Problems to DAGs](https://arxiv.org/abs/2604.04752):
  its distance theorem is approximate and measures distances between
  sets of copies in its DAG, a different interface.
- [Distances in Planar Graphs are Almost for Free!](https://arxiv.org/abs/2603.26313):
  an exact directed planar distance oracle, not a two-DAG realization
  over identified terminals.
- [The Value of Steiner Hubs in Two-Hop Distance Labeling](https://arxiv.org/abs/2611.01106):
  cites the target paper but addresses Steiner two-hop labeling on
  product metrics, not planar two-DAG covers.

Read all 122 entries of the owner's repository manifest;
no matching problem or repository was found. A paginated, read-only
GitHub API list returned 118 public entries for `zianyan233` with no
matching name/description. GitHub repository search for the target
terms under that owner was empty, and the suggested exact slug
`zianyan233/exact-planar-dag-covers` returned HTTP 404 at check time.
This does not establish the absence of inaccessible repositories.
