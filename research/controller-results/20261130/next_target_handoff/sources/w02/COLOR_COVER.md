# A color-cover extension and a 22-vertex witness

Let $h(k)$ be the least order of a finite simple triangle-free graph of chromatic number $k$. The graph below proves $h(5)\le22$. The usual successive Mycielski extensions from the five-cycle give 11 vertices for four colours and 23 for five. Adding one vertex to the 11-vertex base reduces the number of clones needed from eleven to nine, producing the 22-vertex witness. The universal adjacent-ratio estimate in R2.H2 remains open.

Goedgebeur’s maximum-degree extension method deletes a vertex and its neighbourhood, then reconstructs candidates by joining each neighbour of a new apex to an independent set of base vertices. Section 2.2 also discusses filtering these choices using colourings of the base. We derive the minimum-cover recurrence for R2.H2 and give explicit finite certificates within that established construction. [Goedgebeur, §2.2](https://arxiv.org/pdf/1707.07581)

## A necessary and sufficient finite cover

Fix a finite triangle-free graph $F$ with chromatic number $k\ge1$. For each independent set $I_j$ in a chosen family, add one new vertex adjacent to precisely its members among the originals. Leave the new vertices pairwise nonadjacent. Add an apex adjacent to all new vertices and no originals. Call the result $H$. It is triangle-free, and it has a $(k+1)$-colouring by giving all new vertices a fresh colour and the apex an old colour.

For every proper $k$-colouring $c$ of $F$ and every apex colour $a\in[k]$, consider the requirement
$$
  \exists j,\qquad [k]\setminus\{a\}\subseteq c(I_j).
$$
Then $\chi(H)=k+1$ **if and only if every requirement holds**. Indeed a clone with neighbourhood $I_j$ can be coloured exactly when some colour is outside $c(I_j)\cup\{a\}$. Different clones can be coloured independently. Thus a particular pair $(c,a)$ extends to $H$ precisely when it fails its requirement. Enlarging $I_j$ to a maximal independent set preserves all the requirements it meets. It therefore suffices to consider maximal independent neighbourhoods.

Let $\tau(F)$ be the minimum number of neighbourhoods needed. It exists: the original open neighbourhoods achieve the Mycielski extension. In detail, for each optimal colouring and each colour $a$, some vertex of colour $a$ has a neighbour of every other colour. Otherwise recolour every vertex of colour $a$ independently using one of its absent colours, contradicting optimality. We obtain the unconditional finite inequality
$$
 h(k+1)\le |V(F)|+\tau(F)+1.
$$
Different colourings can use the same clone for different reasons. No fixed original has to send its whole neighbourhood to its designated clone.

## An exact adjacent-order recurrence

For every $k\ge2$ the finite construction above yields the **exact identity**
$$
 h(k+1)=1+\min_{F\text{ finite triangle-free},\,\chi(F)=k}\bigl(|V(F)|+\tau(F)\bigr).
$$
For the reverse bound choose a triangle-free $H$ of chromatic number $k+1$ and order $h(k+1)$, and any vertex $w$. Every vertex of this graph has degree at least $k$. Indeed deleting it leaves a $k$-colourable graph by minimality; fewer than $k$ neighbours would allow the colouring to extend. Its nonempty neighbourhood $N(w)$ is independent. Removing $N(w)$ leaves a graph of chromatic number exactly $k$: a smaller value would permit a $k$-colouring of $H$ by using a fresh colour for the entire neighbourhood, and a larger value would contradict minimality. The graph $H-N(w)$ is the disjoint union of the isolated vertex $w$ and $F=H-N[w]$, where $N[w]=N(w)\cup\{w\}$. Since $k\ge2$, $\chi(F)=k$.

Now $H$ is exactly a colour-cover extension of $F$. Its clones are the vertices of $N(w)$, and their original neighbourhoods are independent subsets of $V(F)$. They meet all requirements by the criterion. Therefore $\tau(F)\le\deg_H(w)$ and $1+|V(F)|+\tau(F)\le |V(H)|$. Combining this with the construction bound proves the identity and shows that **every** vertex in every minimizing $H$ yields an optimal base satisfying $\tau(H-N[w])=\deg_H(w)$.

Since $|V(H-N[w])|\ge h(k)$, the same argument gives the graph-specific increment bound $h(k+1)-h(k)\ge 1+\deg_H(w)$ for each $w$. Maximizing over $w$ gives $h(k+1)-h(k)\ge 1+\Delta(H)\ge k+1$ for $k\ge2$.

The minimization has a finite search range. Full cloning of a minimizing $k$-chromatic base gives $h(k+1)\le 2h(k)+1$. An optimal base from any minimizing $H$ has $\tau(F)=\deg_H(w)\ge k$, so the minimization can be restricted to $h(k)\le |V(F)|\le2h(k)-k$. At $k=1$ the argument fails because deleting the closed neighbourhood of a vertex of $K_2$ leaves the empty graph. The identity above is asserted only for $k\ge2$.

In particular R2.H2 is **equivalent** to the existence, for all sufficiently large $k$, of triangle-free $k$-chromatic graphs $F_k$ with
$$
 \frac{|V(F_k)|}{h(k)}\to1,\qquad \frac{\tau(F_k)}{h(k)}\to0 .
$$
Such a family implies the ratio limit from the construction bound and monotonicity. Conversely R2.H2 together with monotonicity gives $h(k+1)/h(k)\to1$. Choose the optimal bases from the recurrence. Both $|V(F_k)|-h(k)$ and $\tau(F_k)$ are nonnegative and their sum is $h(k+1)-h(k)-1=o(h(k))$. Therefore each satisfies its asserted limit. Existence of a family with both bounds remains unresolved.


## The explicit graph

Label a five-cycle $0,1,2,3,4$ in cyclic order. In its Mycielski extension, $5+i$ is the clone of $i$, for $0\le i<5$, and $10$ is the apex. This is the 11-vertex Grötzsch graph $G$. It is triangle-free and four-chromatic by the ordinary Mycielski argument above. Let $F$ be obtained by adding vertex $11$ adjacent to $5,7$. These two vertices are independent, so $F$ is triangle-free. The enumerated colourings or the explicit restriction of the stored colouring show $\chi(F)=4$.

Use these nine independent sets of $F$ as clone neighbourhoods for vertices $12$ through $20$, in the order displayed. Vertex $21$ is the new apex.

| Clone | Original neighbours |
|---|---|
| 12 | 0, 2, 5, 7 |
| 13 | 0, 3, 5, 8 |
| 14 | 2, 4, 7, 9 |
| 15 | 5, 6, 7, 8, 9 |
| 16 | 1, 3, 6, 8, 11 |
| 17 | 1, 4, 6, 9, 11 |
| 18 | 0, 2, 10, 11 |
| 19 | 0, 3, 10, 11 |
| 20 | 2, 4, 10, 11 |

The graph has 22 vertices and 70 edges. Its complete edge list and a proper five-colouring are in `witness_22.json`. Three finite checks support the lower bound on its chromatic number.

* First, `verify_cover_search.py` checks all 1,254 proper four-colourings of $F$ up to permutation of colour names, and all four apex colours. Each of the resulting 5,016 requirements is hit by a displayed clone. A canonical colouring labels the first unseen colour by the next unused integer; each colour orbit has exactly one such representative.
* Second, `verify_witness.py` uses the edge list directly. It detects zero triangles, validates the exhibited five-colouring, and exhausts all labelled four-colour assignments by dynamic vertex ordering and pruning only immediate edge conflicts. It visits 21,305 recursion nodes. It also obtains 30,096 labelled four-colourings of $F$ and 12,480 of $G$. Division by $4!=24$ is exact because every colouring uses all four colours.
* Independently, the reviewer listed the 81 maximal independent sets of the 22-vertex graph. For each of the 3,321 unordered pairs with repetitions, it checked the complement of their union for bipartiteness. None of the 3,295 distinct residual vertex sets induced a bipartite graph. A four-colouring would extend its first two colour classes to a pair of maximal independent sets leaving a bipartite residual. This independent ordinary computation is recorded in the run's `review/WITNESS_22_INDEPENDENT.json`.

## Why nine clones genuinely require changing this base

There are 16 maximal independent sets of $G$. For three chosen optimal colourings the table lists **all** maximal independent sets displaying the required three colours. Tuples specify the colours of vertices $0,1,\ldots,10$ in that order. The table can be checked directly by listing independent sets, and the counts were also checked independently by a complement-clique search.

| Colour tuple | Apex colour | Eligible maximal sets |
|---|---:|---|
| 0,1,2,0,1,3,1,3,0,1,2 | 1 | {0,2,5,7} |
| 0,1,2,0,1,0,1,2,0,1,3 | 1 | {0,2,10} |
| 0,1,0,1,2,0,2,0,1,2,3 | 3 | {3,5,6,8} or {5,6,7,8,9} |

Rotating the first row forces all five open neighbourhoods of the five original cycle vertices. Rotating the second forces all five open neighbourhoods of their clones. These ten sets are distinct, and neither alternative in the third row is among them. Hence $\tau(G)\ge11$. The eleven original open neighbourhoods suffice, so $\tau(G)=11$. This lower bound permits arbitrary independent neighbourhoods, including those unrelated to any original open neighbourhood.

The extension search also establishes $\tau(F)=9$ for the 12-vertex base. Up to the rotations and reflections of the original five-cycle there are twenty possible independent neighbourhoods for the added original vertex. An exhaustive set-cover search on each finds that only the orbit of $\{5,7\}$ has minimum nine. All other orbits have minimum ten or eleven. For each chosen colouring and apex colour the algorithm forms the family of maximal sets meeting its requirement. A hitting set must select a member from a smallest remaining family. Branching over all its members and deleting already hit constraints gives the exact minimum by induction on the number of remaining constraints.

## Reproduction and scope

Run the following from this directory with Python 3. Both scripts use the standard library.

```sh
python verify_cover_search.py
python verify_witness.py
```

The associated exact owner statement is `reductions/Erdos1013.erdos_1013.parts.ii.R2.lean` (blob `e7be8de4faaf2eb62839ea36be8fc5ea1207e753`). The finite graph bound and the colour-cover criterion are ordinary mathematical and computational results. The accepted Lean proof for R2.H1 concerns the conditional ratio limit. It does not verify these separate results.
