# Independent review of the domination counterexample

**Verdict: PASS as an ordinary exact finite computation and argument.** No Lean verification or catalog closure is asserted.

The reviewed certificate establishes

\[
\boxed{\tau(F)\le9<11=\tau(G)}
\]

for the two explicitly listed triangle-free, 4-chromatic graphs. Thus the claimed preservation of this color-cover parameter under the specified strict neighborhood-domination extension is false. The certificate does not establish the exact value of \(\tau(F)\).

## Exact identities and rerun

| Artifact | SHA256 |
|---|---|
| `verify_w02_domination_audit.py` | `411bd2eab6525ffc6f042ccea3247c2f586e61417e948010dcfd787cac7ad3d2` |
| `W02_DOMINATION_CHECK.json` | `c305789a3d5009c97f91ecc77d0e550f2dd42650c322be2fb74bfeb215041797` |

One exact rerun was performed on a temporary copy of the script. It exited with code 0 and reproduced the saved JSON **byte for byte**. The original script and result were not modified. No wider graph or coloring search was performed.

The reproduced counts were:

| Quantity | Value |
|---|---:|
| Canonical proper 3-colorings of G | 0 |
| Canonical proper 4-colorings of G | 520 |
| Canonical proper 4-colorings of F | 1254 |
| F coloring/distinguished-color requirements checked | 5016 |
| Maximal independent sets of G | 16 |
| Distinct forced maximal sets in the lower-bound certificate | 10 |

## Coloring enumeration, including unused colors

The restricted-growth enumerator is complete modulo color-name permutations. At the next vertex it permits every existing label and, if fewer than k labels have appeared, one new label. Every proper coloring with at most k used colors has a unique such relabeling, obtained by naming colors in order of first appearance. The adjacency rejection checks exactly the edges to previously assigned vertices.

It does **not** require all palette colors to be used. A coloring using fewer colors appears with an initial segment of labels; its unused labels remain in the full palette. The script checks every distinguished color `a in range(4)`, including such unused labels. The cover condition is invariant under a simultaneous permutation of coloring labels and the distinguished label, so the quotient loses no requirement.

For these particular graphs, unused colors cannot occur in a proper 4-coloring anyway: G has no proper 3-coloring, and F contains G. The explicit assertion that every enumerated 4-coloring uses all four colors is therefore a consistent additional check, not an assumption that silently deletes cases.

## Graph hypotheses and the upper bounds

The edge builder checks vertex ranges, ordering and duplicate edges. The common-neighbor check on every edge correctly excludes every triangle.

G has chromatic number 4 because its complete canonical 3-coloring list is empty and its 4-coloring list is nonempty. F contains the unchanged induced copy of G, and its nonempty 4-coloring list establishes the same chromatic number. Independently, any 4-coloring of G extends to F by coloring vertex 11 like vertex 1, since

\[
N_F(11)=\{5,7\}\subsetneq\{0,2,5,7\}=N_F(1).
\]

Vertices 1 and 11 are nonadjacent. This is exactly the stated strict neighborhood-domination extension; deleting vertex 11 returns G.

Each of the nine proposed sets is checked to be independent in F. For each of all 1254 canonical proper 4-colorings and all four choices of a, `eligible` requires the set of colors on a member to contain the entire palette minus a. This is precisely the color-cover condition: colors other than a must all occur, and occurrence of a is allowed. All 5016 requirements are checked, giving \(\tau(F)\le9\).

For G, the eleven open neighborhoods are independent because G is triangle-free, and their cover property is checked on all 2080 canonical requirements. There is also a direct general argument: in any proper 4-coloring of a 4-chromatic graph, for each color a some vertex of color a must have neighbors in every other color. Otherwise all vertices of color a can be recolored independently with absent neighboring colors, eliminating a and giving a 3-coloring. Hence the neighborhoods provide \(\tau(G)\le11\).

## Why the lower bound eleven is valid

Every independent set in a finite graph is contained in a maximal independent set. Enlarging a set cannot remove a color it already meets, so every indexed cover can be enlarged to maximal members without increasing its number of indices. Duplicate enlarged members do not undermine a lower bound that forces distinct maximal sets.

The script enumerates all 2048 vertex subsets of G. Its maximality test is exact: an independent set is maximal precisely when every outside vertex has a neighbor in it. It finds 16 maximal independent sets.

The first two specified coloring/distinguished-color rows each admit exactly one maximal covering set. Their five rotations force ten distinct maximal sets. These are the neighborhoods of vertices 0 through 9. The third row admits no one of those ten, forcing an additional member. Thus any maximal-enlarged cover, and hence any original cover, has at least eleven indices.

A short hand check supports the critical forced-row argument independently of the maximal-set enumeration:

- In the first row, a is 1 and colors 0, 2 and 3 must be hit. The color-3 vertices are 5 and 7. Vertex 10, one of the color-2 choices, is adjacent to both, so the color-2 representative must be 2. Of the color-0 choices 0, 3 and 8, only 0 is nonadjacent to 2. An independent set meeting the three colors is therefore contained in the unique maximal set \(\{0,2,5,7\}=N_G(1)\).
- In the second row, the only color-3 vertex is 10, which excludes all clone vertices. The required color-2 representative is then 2, and the required color-0 representative is 0. The unique maximal extension is \(\{0,2,10\}=N_G(6)\).
- The simultaneous cyclic rotation of original vertices and clones preserves the edge list and fixes vertex 10. The two rows therefore force \(N_G(v)\) for all \(0\le v\le9\).

In the third row, a is 3, so colors 0, 1 and 2 must all be hit. The following selected missing colors witness failure of every forced neighborhood:

| v | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A required color missing from N_G(v) | 0 | 1 | 0 | 1 | 2 | 0 | 1 | 0 | 1 | 2 |

The script additionally confirms that the only maximal options for this last row are \(\{3,5,6,8\}\) and \(\{5,6,7,8,9\}\), both outside the forced ten. Only their exclusion from the ten is needed for the lower bound.

Combining the lower bound with the eleven-neighborhood upper bound gives \(\tau(G)=11\).

## Scope

The canonical quotient, full-palette requirements, maximal enlargement and distinct-set counting are sound. No missing case or unsupported strengthening was found. This is an exact finite counterexample supported by inspected Python and a successful rerun, with a hand explanation of its lower-bound mechanism. It is not a machine-checked Lean certificate, and the upper bound on F is not an exact-minimum claim.

No remote repository, worker state, lease or catalog entry was changed during this review.
