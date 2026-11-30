# An ordinary nine-requirement lower-bound certificate for F

**Independent conclusion: the displayed twelve-vertex graph satisfies
\(\tau(F,4)\ge 9\).** Together with the previously checked nine-set cover,
this gives \(\tau(F,4)=9\). The new lower-bound argument uses nine explicit
proper colorings and a complete structural classification of eighteen
maximal independent sets. It uses no external minimum-order theorem.

This review checks the exact nine rows selected in the separate certificate
at SHA256 `cd4f9e5e5f295cdccdde2f669a35883be44a2984f7d7c06c5ba7df5697a5cc90`. Its independent checker classifies eleven
original-vertex patterns, tests the nine selected colorings, and compares
all eighteen maximal sets against each row. It does not enumerate all
colorings, search for covers, or rely on an optimization result.

## 1. The graph and the cover condition

The original vertices `0,1,2,3,4` form a five-cycle. For each `i` modulo
five, the shadow vertex `5+i` is adjacent to `i-1` and `i+1`. Vertex `10`
is adjacent to all five shadows. Vertex `11` is adjacent exactly to
`5` and `7`. These rules specify all twenty-two edges.

A cover is an indexed family of independent sets such that, for every
proper coloring with palette `{0,1,2,3}` and every apex color, one member
contains every color other than the apex color. Repeated members are
allowed. All nine requirements below use apex color `3`, so a member
serves a row exactly when it contains colors `0`, `1`, and `2` in that row.

## 2. Complete list of maximal independent sets

Use the following labels. Maximal means maximal by inclusion.

| Label | Vertices of the maximal independent set |
| --- | --- |
| 0 | `{0,2,5,7}` |
| 1 | `{0,3,5,8}` |
| 2 | `{3,5,6,8}` |
| 3 | `{0,5,7,8}` |
| 4 | `{2,4,7,9}` |
| 5 | `{2,5,7,9}` |
| 6 | `{4,6,7,9}` |
| 7 | `{5,6,7,8,9}` |
| 8 | `{0,3,8,11}` |
| 9 | `{1,3,6,8,11}` |
| 10 | `{2,4,9,11}` |
| 11 | `{1,4,6,9,11}` |
| 12 | `{1,6,8,9,11}` |
| 13 | `{0,2,10,11}` |
| 14 | `{0,3,10,11}` |
| 15 | `{1,3,10,11}` |
| 16 | `{1,4,10,11}` |
| 17 | `{2,4,10,11}` |

Here is a short completeness proof for this list.

If a maximal independent set contains `10`, it contains no shadow vertex.
It must contain `11`, since all of `11`'s neighbors are absent. Its original
vertices must be a maximal independent set of the five-cycle, hence one
of its five nonadjacent pairs. This gives exactly \(M_{13},\ldots,M_{17}\).

Suppose instead that `10` is absent. Write \(A\) for the set of original
vertices and \(t\) for whether `11` is present. The five-cycle has no
independent triple, so \(A\) is empty, a singleton, or one of the five
nonadjacent pairs: exactly eleven possibilities. Since the shadows are
mutually nonadjacent, maximality forces the inclusion of **every** shadow
that has no neighbor in \(A\), subject also to excluding `5,7` when
\(t=1\). Thus each pair \((A,t)\) determines at most one maximal set.
The entire case table is below. An addable vertex explicitly rules out
maximality in every rejected case.

| Original vertices A | Vertex 11 absent | Vertex 11 present |
| --- | --- | --- |
| `{}` | $M_{7}$ | Add vertex 1 |
| `{0}` | $M_{3}$ | Add vertex 3 |
| `{1}` | Add vertex 11 | $M_{12}$ |
| `{2}` | $M_{5}$ | Add vertex 4 |
| `{3}` | $M_{2}$ | Add vertex 1 |
| `{4}` | $M_{6}$ | Add vertex 1 |
| `{0,2}` | $M_{0}$ | Add vertex 10 |
| `{0,3}` | $M_{1}$ | $M_{8}$ |
| `{1,3}` | Add vertex 11 | $M_{9}$ |
| `{1,4}` | Add vertex 11 | $M_{11}$ |
| `{2,4}` | $M_{4}$ | $M_{10}$ |

Every accepted case is independent and blocks every omitted vertex. The
five cases containing `10` and these thirteen cases exhaust all maximal
independent sets. This establishes completeness without searching through
all subsets of the twelve-vertex set.

## 3. Nine proper colorings with disjoint eligible families

Each tuple lists the colors of vertices `0` through `11` in order. Every
edge has differently colored endpoints in every row. The final column
lists **all** maximal independent sets containing required colors
`0,1,2`; apex color `3` is the same for every row.

| Row | Color tuple on vertices 0 through 11 | All eligible maximal sets |
| --- | --- | --- |
| 1 | `0,3,1,0,3,2,3,2,0,3,1,0` | $M_{0}$ |
| 2 | `3,0,3,1,0,1,2,2,2,2,3,3` | $M_{9}$ |
| 3 | `3,0,3,0,1,2,2,1,2,2,3,3` | $M_{11}$ |
| 4 | `0,3,1,0,3,0,3,1,0,3,2,3` | $M_{13}$ |
| 5 | `0,1,0,1,3,0,1,0,1,3,2,3` | $M_{14}$ |
| 6 | `0,3,0,3,1,0,3,0,3,1,2,3` | $M_{17}$ |
| 7 | `0,1,0,1,3,2,1,3,1,3,0,0` | $M_{1}$, $M_{3}$ |
| 8 | `0,3,0,3,1,2,3,2,3,1,0,0` | $M_{4}$, $M_{5}$ |
| 9 | `0,1,0,1,2,0,2,0,1,2,3,3` | $M_{2}$, $M_{7}$ |

The nine families in the final column are pairwise disjoint. In particular,
the first six rows force six different maximal sets, while the last three
require one choice from each of the disjoint pairs
\(\{M_1,M_3\}\), \(\{M_4,M_5\}\), and \(\{M_2,M_7\}\).
None of these choices belongs to one of the six singleton families.

Every independent set can be enlarged to a maximal independent set, and
such enlargement preserves all colors already present. Therefore an
arbitrary independent set cannot serve two of the nine rows: a maximal
extension would then appear in two disjoint families. A covering family
must serve each row, so it needs at least nine indexed members. This is
the required inequality \(\tau(F,4)\ge9\), including when repetitions are
allowed in the family.

Equivalently, give each selected requirement weight one. Every independent
set has total covered weight at most one, while all requirements have total
weight nine. This is an integral packing certificate, with no rounding or
numerical optimization assumption.

## 4. Matching upper bound and independent check

The existing nine-set cover is

\[
M_0,M_1,M_4,M_7,M_9,M_{11},M_{13},M_{14},M_{17}.
\]

Its coverage of all proper four-colorings and all apex colors was already
checked in `next_target_handoff/W02_DOMINATION_CHECK.json`, whose SHA256 is
`c305789a3d5009c97f91ecc77d0e550f2dd42650c322be2fb74bfeb215041797`.
The earlier independent counterexample review checked that verification
and its treatment of color-permutation orbits. This lower-bound review
does not repeat that complete upper-bound calculation. Combining the
established upper bound with the new packing proof gives exact value nine.

Reproduce this independent structural lower-bound check with:

```sh
python3 verify_structural_lower_bound.py
```

The checker reads `LOWER_BOUND_CERTIFICATE.json`, reconstructs the exact
graph from its five-cycle construction, verifies the maximal-set
classification, checks every selected coloring and every eligible family,
and confirms disjointness. `STRUCTURAL_CHECK.json` records PASS and the
certificate/checker hashes. The classification is independent of the
other checker's enumeration of all vertex subsets.

This is an ordinary finite certificate, not a Lean or catalog verdict.
No remote file, worker lease, or source in the twenty-seven-helper bundle
was modified.
