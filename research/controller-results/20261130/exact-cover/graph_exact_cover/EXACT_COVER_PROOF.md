# Exact independent color-cover number of the 12-vertex example

## Result and provenance

\[
\boxed{\tau(F,4)=9.}
\]

The upper bound is witnessed by the existing nine-set family. The matching lower bound now has a compact certificate: **nine proper-coloring/apex requirements whose eligible maximal-independent-set families are pairwise disjoint**. Six requirements force individual maximal sets, and three require a choice from separate pairs.

The prior w02 [COLOR_COVER.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md) already asserted \(\tau(F,4)=9\), based on an exhaustive minimum-cover search. The earlier independent audit in this session established only \(\tau(F,4)\le9\). This package closes that audit gap with a different, small packing certificate and independently rechecks the upper bound. It does **not** claim a novel mathematical result.

No external minimum-order result such as \(h_3(5)=22\) is assumed. This is an ordinary mathematical and computational certificate, not a Lean/kernel or catalog verdict.

## 1. Precise definition

Use the palette \(K=\{0,1,2,3\}\). An indexed family of independent sets \(I_1,\ldots,I_r\) is an independent color cover if

\[
 \forall c:V(F)\to K\text{ proper},\quad
 \forall a\in K,\quad
 \exists j\in\{1,\ldots,r\},\quad
 K\setminus\{a\}\subseteq c(I_j).
\]

The set \(I_j\) may also contain color \(a\). Repeated members are allowed; \(r\) counts the indexed sets. Let \(\tau(F,4)\) be the least feasible \(r\). The displayed upper witness proves nonemptiness of the feasible counts, so no empty-infimum convention is involved.

For each selected coloring/apex pair, call an independent set **eligible** when it contains every required color. Eligibility is preserved when an independent set is enlarged.

## 2. The graph

Vertices \(0,1,2,3,4\) form a five-cycle, with indices interpreted modulo five. Vertex \(5+i\) is adjacent to \(i-1\) and \(i+1\). Vertex \(10\) is adjacent to all five shadow vertices \(5,\ldots,9\). Finally, vertex \(11\) is adjacent exactly to \(5\) and \(7\). These rules give the complete edge list

\[
\begin{aligned}
 &(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),\\
 &(1,7),(2,3),(2,6),(2,8),(3,4),(3,7),\\
 &(3,9),(4,5),(4,8),(5,10),(5,11),(6,10),\\
 &(7,10),(7,11),(8,10),(9,10)
\end{aligned}
\]

There are twelve vertices and twenty-two edges. The finite checker verifies triangle-freeness, absence of a proper three-coloring, and existence of proper four-colorings. In particular, \(\chi(F)=4\).

This is the strict-domination example because

\[
 N_F(11)=\{5,7\}\subsetneq\{0,2,5,7\}=N_F(1).
\]

Removing vertex \(11\) gives the eleven-vertex graph \(G\), whose independently checked cover number was eleven. The exact comparison is therefore \(9=\tau(F,4)<\tau(G,4)=11\).

## 3. All maximal independent sets

The graph has exactly the following eighteen maximal independent sets. Indices start at zero.

| Label | Vertices |
|---|---|
| \(M_{0}\) | \(\{0,2,5,7\}\) |
| \(M_{1}\) | \(\{0,3,5,8\}\) |
| \(M_{2}\) | \(\{3,5,6,8\}\) |
| \(M_{3}\) | \(\{0,5,7,8\}\) |
| \(M_{4}\) | \(\{2,4,7,9\}\) |
| \(M_{5}\) | \(\{2,5,7,9\}\) |
| \(M_{6}\) | \(\{4,6,7,9\}\) |
| \(M_{7}\) | \(\{5,6,7,8,9\}\) |
| \(M_{8}\) | \(\{0,3,8,11\}\) |
| \(M_{9}\) | \(\{1,3,6,8,11\}\) |
| \(M_{10}\) | \(\{2,4,9,11\}\) |
| \(M_{11}\) | \(\{1,4,6,9,11\}\) |
| \(M_{12}\) | \(\{1,6,8,9,11\}\) |
| \(M_{13}\) | \(\{0,2,10,11\}\) |
| \(M_{14}\) | \(\{0,3,10,11\}\) |
| \(M_{15}\) | \(\{1,3,10,11\}\) |
| \(M_{16}\) | \(\{1,4,10,11\}\) |
| \(M_{17}\) | \(\{2,4,10,11\}\) |

### Completeness of this list

If a maximal independent set contains vertex \(10\), it contains no shadow vertex. It must contain \(11\), whose only neighbors are then absent. Its original vertices form a maximal independent set of the five-cycle, hence one of its five nonadjacent pairs. This gives exactly \(M_{13},\ldots,M_{17}\).

If vertex \(10\) is absent, let \(A\) be the chosen subset of the five original vertices, and distinguish whether \(11\) is present. An independent subset of the five-cycle is empty, a singleton, or one of its five nonadjacent pairs: eleven possibilities. For each choice, maximality forces every shadow with no chosen neighbor to be included. If \(11\) is present, shadows \(5\) and \(7\) are excluded.

The complete remaining table is below. In a rejected case, the listed extra vertex can be added, proving that the forced candidate is not maximal.

| Original subset \(A\) | Vertex 11 absent | Vertex 11 present |
|---|---|---|
| \(\varnothing\) | \(M_7\) | Add 1 |
| \(\{0\}\) | \(M_3\) | Add 3 |
| \(\{1\}\) | Add 11 | \(M_{12}\) |
| \(\{2\}\) | \(M_5\) | Add 4 |
| \(\{3\}\) | \(M_2\) | Add 1 |
| \(\{4\}\) | \(M_6\) | Add 1 |
| \(\{0,2\}\) | \(M_0\) | Add 10 |
| \(\{0,3\}\) | \(M_1\) | \(M_8\) |
| \(\{1,3\}\) | Add 11 | \(M_9\) |
| \(\{1,4\}\) | Add 11 | \(M_{11}\) |
| \(\{2,4\}\) | \(M_4\) | \(M_{10}\) |

Each accepted candidate is independent and blocks every omitted vertex. Thus there are five maximal sets containing \(10\), eight with neither \(10\) nor \(11\), and five with \(11\) but without \(10\). These exhaust the eighteen listed sets.

This structural classification was independently supplied and checked by the sibling reviewer. Our standalone verifier additionally regenerates the list from all \(2^{12}\) vertex subsets.

## 4. The nine-row lower certificate

All rows use the **same apex color \(3\)**. A set is eligible for a row exactly when it displays colors \(0,1,2\). Each tuple lists the colors of vertices \(0,\ldots,11\), in that order.

| Row | Proper color tuple | All eligible maximal independent sets |
|---|---|---|
| 1 | \((0,3,1,0,3,2,3,2,0,3,1,0)\) | \(M_{0}\) |
| 2 | \((3,0,3,1,0,1,2,2,2,2,3,3)\) | \(M_{9}\) |
| 3 | \((3,0,3,0,1,2,2,1,2,2,3,3)\) | \(M_{11}\) |
| 4 | \((0,3,1,0,3,0,3,1,0,3,2,3)\) | \(M_{13}\) |
| 5 | \((0,1,0,1,3,0,1,0,1,3,2,3)\) | \(M_{14}\) |
| 6 | \((0,3,0,3,1,0,3,0,3,1,2,3)\) | \(M_{17}\) |
| 7 | \((0,1,0,1,3,2,1,3,1,3,0,0)\) | \(M_{1}\), \(M_{3}\) |
| 8 | \((0,3,0,3,1,2,3,2,3,1,0,0)\) | \(M_{4}\), \(M_{5}\) |
| 9 | \((0,1,0,1,2,0,2,0,1,2,3,3)\) | \(M_{2}\), \(M_{7}\) |

The colorings can be checked by comparing the colors at the endpoints of each of the twenty-two edges. The eligible-family column is obtained by checking the eighteen explicitly classified maximal sets against the required colors \(0,1,2\). These are small finite checks, independently verified by both checkers.

For example, in row 1 an eligible set must use a color-2 vertex, either \(5\) or \(7\). This excludes vertex \(10\), so its color-1 vertex must be \(2\). Of the color-0 vertices, only \(0\) can coexist with \(2\) and the selected shadow. Every eligible independent set is therefore contained in \(M_0=\{0,2,5,7\}\). Rows 4–6 have color 2 only at vertex \(10\), making their forced pairs of original vertices particularly immediate.

The nine eligible families are

\[
\{M_0\},\ \{M_9\},\ \{M_{11}\},\ \{M_{13}\},\
\{M_{14}\},\ \{M_{17}\},\
\{M_1,M_3\},\ \{M_4,M_5\},\ \{M_2,M_7\}.
\]

They are pairwise disjoint.

### Proof that every cover has at least nine members

Every independent set extends to a maximal independent set, because the graph is finite. Enlargement preserves each color already present. Consequently, if one independent set served two selected rows, a maximal extension would also serve both and would occur in two disjoint eligible families. That is impossible.

A covering family must serve all nine selected proper-coloring/apex pairs. Each indexed member serves at most one of them. Hence it has at least nine members:

\[
\tau(F,4)\ge9.
\]

This argument allows repeated sets in the family. Equivalently, give each selected requirement weight one. Every independent set covers total selected weight at most one, while the total required weight is nine. This is an integral packing certificate; no numerical optimizer or rounding argument is needed.

## 5. Matching upper bound

The existing independent family is

\[
\mathcal I=
\{M_0,M_1,M_4,M_7,M_9,M_{11},M_{13},M_{14},M_{17}\}.
\]

Its nine sets are independent. The standalone verifier checks the defining cover condition for every proper labeled four-coloring and every apex color.

The enumeration assigns colors to vertices \(0,\ldots,11\) successively, tries each of the four palette values, and prunes only when an edge to an already assigned vertex has equal endpoint colors. Thus every proper labeled coloring is generated exactly once. It finds **30,096** such colorings and verifies all **120,384** coloring/apex requirements against the nine sets.

The previous symmetry-reduced audit found **1,254** canonical colorings and **5,016** requirements. These counts agree: no three-coloring exists, so every proper four-coloring uses all four colors and its color-permutation orbit has \(4!=24\) members. Restricted-growth labels choose one representative per orbit. The new checker reports this cross-check, but its upper-bound verdict does not rely on symmetry reduction.

Therefore \(\tau(F,4)\le9\). Combining the two bounds proves

\[
\boxed{\tau(F,4)=9}.
\]

## 6. Reproducible evidence and verification boundaries

The package is self-contained: **certificate.json** contains the exact graph, all eighteen maximal sets, the nine lower rows, and the nine-set upper witness. **verify_exact_cover.py** reconstructs the graph independently from its five-cycle construction and performs exact finite checks using only Python's standard library.

From this directory, run:

    python3 verify_exact_cover.py

The saved **verification_result.json** reports:

- All 4,096 vertex subsets examined.
- Exactly 155 independent subsets and eighteen maximal independent sets.
- Nine proper lower rows with eligible-family sizes \(1,1,1,1,1,1,2,2,2\).
- No independent subset satisfying two selected lower requirements.
- No proper three-coloring.
- All 30,096 labeled proper four-colorings and all 120,384 apex requirements checked.
- Exact lower and upper bounds both equal to nine.

The independent structural reviewer uses a different lower-bound route: the eleven original-vertex patterns and presence/absence of \(11\), followed by the five cases containing \(10\). Its checker verifies the nine rows without enumerating all vertex subsets, all colorings, or covers. It returned PASS for the exact frozen certificate.

Frozen certificate SHA-256:

**cd4f9e5e5f295cdccdde2f669a35883be44a2984f7d7c06c5ba7df5697a5cc90**

Standalone checker SHA-256:

**92a599b32a080c00012342f0dfd14ae0bdd661c0a5f9b5b52d53f2d23a24a345**

The baseline graph/upper-witness source is pinned in the certificate: same-repository COLOR_COVER.md at commit **719c3fae0a23c0bd40618690a619f258349210d5**, Git blob **40d0dc94456d688dfce1dee5e89c11d1c29eaa78**. The earlier independent audit script has SHA-256 **411bd2eab6525ffc6f042ccea3247c2f586e61417e948010dcfd787cac7ad3d2**.

The twenty-seven generic helper lemmas have a separate Lean verification record. This package establishes the stated finite cover number by an ordinary certificate; the larger conjectures remain outside its scope.

