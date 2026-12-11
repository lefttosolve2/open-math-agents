# An exact enclosure for fixed polyhex growth

Let \(H(n)\) count finite connected \(n\)-site sets of the triangular lattice up to translation. Use axial coordinates with steps \(\pm(1,0),\pm(0,1),\pm(-1,1)\). These are the six edge neighbours of a hexagon in the hexagonal tiling. The certified enclosure is **[5.05264, 5.4166]**. Running `python3 -I run.py` with Python 3.12 and NumPy regenerates both certificates using integer arithmetic.

The limit \(\lambda_H=\lim_n H(n)^{1/n}\) exists. Place the highest site of the rightmost occupied column of the first animal immediately to the left of the lowest site of the leftmost occupied column of the second, at the same height. Across the seam, a diagonal step from left to right decreases height, so the two animals meet only by the horizontal edge. Every occupied column is nonempty between the extreme columns. Given the first size, the strictly increasing prefix sums of column sizes recover the seam. This proves \(H(m+n)\ge H(m)H(n)\), giving the limit by superadditivity of the logarithms. A depth-first traversal of a spanning tree gives at most \(6^{2(n-1)}\) traversal words for an anchored size-\(n\) animal, so the limit is finite.

## Lower bound on a twisted cylinder

The map \((x,y)\mapsto x+Wy\) sends the six steps to the jumps \(\pm1,\pm W,\pm(W-1)\) on the integers. Any finite connected set in this quotient with minimum 0 lifts to a plane animal of the same size. Root a spanning tree at 0 and lift each edge using its signed lattice step. The lifted vertices project to distinct original vertices. If two lifted sets differ by a plane translation, their quotient sets differ by an integer translation, which is zero since both minima are 0. Thus the construction is injective on the normalized quotient sets.

After occupying 0, scan vertices in increasing order. The state records, for each processed occupied component, a mask of the next \(W\) vertices to which it has an edge. A component's last contact is its largest occupied vertex plus \(W\). These last contacts are distinct and order the masks. An empty decision shifts all masks and rejects if a component loses its final contact. An occupied decision joins exactly the components with the current vertex in their masks. Their shifted masks are combined with the future contacts of the new vertex. Other shifted masks stay separate. The mask code packs the fields into unsigned 64-bit words. Every live component has a vertex among the last \(W\) positions. Their largest vertices cannot be consecutive because unit jumps join consecutive occupied vertices, so a frontier has at most \(\lceil W/2\rceil\) components. Hash multiplication wraps in unsigned 64-bit arithmetic. Before sharing an index, the hash table compares every word of the keys. A small exhaustive test compares both accepted and rejected words with direct graph connectivity after adding a closing block.

A live empty move decreases the highest contact bit of the first mask by one. The rejecting state contributes zero, so every row has at most W possible empty-run lengths before a live occupied decision. Define \(M\) to count all moves consisting of zero or more empty decisions followed by an occupied decision. Different numbers of empty decisions count separately. The verifier applies \(M\) to a vector \(v\) by evaluating \(w_i=v_{o(i)}+w_{e(i)}\) in order of increasing highest contact bit, with zero at the rejecting state. It checks \(q w_i\ge p v_i\) for the asserted endpoint \(p/q\), and verifies that the initial state has positive weight. Entries are nonnegative by construction. The sum defining any \(w_i\) contains at most \(W\) entries of \(v\). The checked bound on \(W\max_i v_i\) also covers the two cross products and the integer search update.

There are therefore at least \((p/q)^k v_{\rm initial}/\max_i v_i\) live paths of \(k\) moves. Complete each path by occupying the next \(W\) consecutive vertices after its last occupied vertex. Every processed component has a contact in this block, and unit jumps connect the block. The set has \(k+W+1\) occupied vertices. Removing the \(W\) largest vertices recovers the path because the scan decisions up to the last occupied vertex are fixed by the remaining set. Taking roots gives \(\lambda_H\ge p/q\). The contact-mask representation develops the construction of [PR #222614](https://github.com/lefttosolve2/open-math-agents/pull/222614).

## Upper bound by marked sets

For disjoint finite site sets \(S,F\), write \(C_{S,F}(t)\) for the series counting finite occupied sets containing the marks \(S\), avoiding \(F\), and having at least one mark in each occupied component. The empty mark set gives 1. At all nonempty states the constant term vanishes. Translating the leftmost cell of the lowest row to the origin gives distinct representatives of fixed polyhexes in the class with mark \((0,0)\) and forbidden sites \((-1,0),(0,-1),(1,-1)\).

In each class choose a marked pivot. Enumerate every occupation subset of its neighbours outside \(S\cup F\). Delete the pivot, add the occupied neighbours to the marks, and add the pivot and vacant neighbours to the exclusions. The resulting branch contributes \(t\) times the child class. Deletion leaves a mark in every component because any path to the deleted pivot ends with one of its newly marked neighbours. Adding the pivot reverses the operation.

Partition the residual marks into the ordered groups chosen by the program. Assign each site outside the residual marks that touches a group to the first group it touches. Colour the marks and occupied assigned neighbours by their groups. Spread colours to the remaining sites along occupied edges, in simultaneous rounds, choosing the first available colour. Each coloured site has a path of its colour to a mark. A piece therefore avoids the inherited forbidden sites, the other marks and the sites assigned to other groups. Call this full barrier for a piece \(B\). The disjoint pieces recover the input by union, preserving total size. For every branch, the generator constructs a child with the required geometric inclusion. Its flood retains only exclusions in the original branch barrier. Translation and one common lattice symmetry put the marks and successive exclusion layers in canonical coordinates. A retained prefix drops some of these exclusions. Matching after deleting an exclusion also gives a subset of the full barrier. The arithmetic audit uses the resulting branches in every row. Each aligned child has exactly the required marks and retains a subset \(F'\subseteq B\). The construction develops the marked recurrence in [PR #221128](https://github.com/lefttosolve2/open-math-agents/pull/221128) and the adaptive search and geometric audit in [PR #223615](https://github.com/lefttosolve2/open-math-agents/pull/223615).

## Discounts for exclusions and intersections

Work on a finite periodic lattice \((\mathbb Z/L\mathbb Z)^2\) of side \(L>100\). For the selected rows, the geometric audit checks the local coordinates used for the retained barriers, alignments and searches. All these coordinates lie in a box of coordinate width less than \(L-1\). The other rows use undiscounted bounds from the constructive inclusion in the preceding section. Reduction modulo \(L\) preserves the local sites, required edges and inclusions. The marked generating series become finite polynomials.

At fugacity \(t>0\), sample a member of a marked class with probability proportional to \(t^{|A|}\). If an unqueried allowed site touches a known occupied site, its conditional probability of occupancy is at least \(p(t)=t/(1+t)\). Adding that site maps each compatible set missing it injectively to a compatible set containing it, multiplying the weight by \(t\). This estimate holds under any history of queried occupancies and with any further exclusions already imposed. To couple to independent site percolation with parameter \(p(t)\), explore the percolation cluster of the marks. At each newly reached neighbour, use the same fresh uniform draw for its independent site status and for its conditional status in the weighted set. Every site reached by the independent cluster is then occupied in the sampled set. Complete unqueried occupancies from the appropriate conditional law.

For each missing exclusion in \(B\setminus F'\) the audit finds, when possible, its shortest distance \(d\le6\) from a mark by paths whose internal sites avoid \(B\). It also counts its \(k\) neighbours in the preceding layer. The occupancy probability of that exclusion is at least
\[
h(t)=p(t)\quad(d=1),\qquad
h(t)=p(t)^{d-1}\big[1-(1-p(t))^k\big]\quad(d>1).
\]
For \(d>1\), require the target and at least one predecessor to open. Select the first open predecessor and require the intermediate sites on its fixed shortest route to open. The intermediate sites lie in strictly earlier layers. Their independent probabilities give the displayed bound. The ratio for reinstating an exclusion is at most \(1-h(t)\). Apply the ratios successively. Every tested path avoids the entire barrier apart from its target, so the same estimate holds in any order.

For a two-child branch, first reinstate the full barriers in each child. Sample the resulting pieces independently according to their respective weights. If the two explored neighbourhoods intersect, the audit bounds the chance of a common occupied site from below by \(p(t)^d\), where \(d\le6\) is an upper bound on the total length of two routes to a common site, one route in each allowed region. Independence between the two weighted samples gives this probability from the percolation coupling. Every pair coming from the colouring injection consists of disjoint pieces. The branch therefore gains one extra factor of at most \(1-p(t)^d\) beyond the restoration of its exclusions.


The priority rule in the colouring gives an alternative discount for a two-child branch. The verifier uses the following priority discount when it finds eligible targets. Otherwise it can use the intersection discount above. A distance-two
target in the second group's allowed region lies outside its precoloured
layer. If it touches an occupied precoloured neighbour of the first group,
it takes the first colour in round one. A two-edge path within the second
group's allowed region and the first group's precoloured neighbour give a
three-site event implying that the pair of pieces cannot occur in the image.
The audit selects up to seven such events. It uses exact inclusion-exclusion
on the selected events in the independent percolation copies, counting a
joint event with \(d\) distinct unmarked sites as \(p(t)^d\).
The resulting probability \(h(p)\), as a function of site parameter \(p\),
satisfies \(p h'(p)\le 3h(p)\). For \(0<r<p\), thin the open sites at \(p\)
independently with retention probability \(r/p\). If at least one event
holds at \(p\), select one deterministically. Its three open sites survive
with probability \((r/p)^3\), giving \(h(r)\ge (r/p)^3h(p)\).
Taking a left difference quotient proves the derivative bound.

Let \(D(t)=\prod_j(1-h_j(t))\) be the product of these allowed discounts. Each \(h_j\) is nondecreasing and satisfies \(t h_j'(t)\le 6h_j(t)\). For the predecessor expression this follows from concavity of \(1-(1-p)^k\) as a function of \(p\), together with \(t p'(t)\le p(t)\). Where \(D(t)\ge 0.86\),
\[
\sum_j\frac{h_j(t)}{1-h_j(t)}
\le D(t)^{-1}-1\le 7/43.
\]
The first inequality follows by expanding \(\prod_j(1+h_j/(1-h_j))\). Thus the logarithmic derivative of \(tD(t)\) with respect to \(\log t\) is at least \(1-42/43>0\) on this region. Once the decreasing \(D(t)\) reaches 0.86, the clipped expression is \(0.86t\). Hence for \(0\le t\le x\), the entire branch multiplier is at most \(x\max(0.86,D(x))\).

The audit rounds each probability downward on the grid \(1/R\), \(R=10^7\). Starting at \(c=R\), it replaces \(c\) by \(\max(0.86R,c-\lfloor c\lfloor Rh\rfloor/R\rfloor)\) for each term. The result \(c_e/R\) bounds the clipped discount from above. The probability table may use an evaluation point below \(x\) because all the probabilities are nondecreasing.

## Exact supersolution

The candidate weights \(q_i\) are positive integers at scale \(Q\), with weight \(Q\) in the unit slot. For upper endpoint \(u/v=1/x\), the final audit verifies each row using Python integers:
\[
u q_i Q R > v\sum_{e\ {\rm in\ row}\ i} c_e q_{l(e)}q_{r(e)}.
\]
Unit slots pad shorter products. The candidate search uses fixed-point integer updates. For the rows selected for possible quantitative discounts, a separate audit reconstructs all occupation branches, checks the child alignments and derives the discounts. The remaining rows use unit factors and the constructive geometric inclusion. The final integer inequality is checked for every row.

On a fixed torus, all nonempty marked polynomials start at zero. If any first reaches its assigned value \(q_i/Q\) at some \(t\le x\), all the other polynomials are still at most their assigned values. The branch bounds and strict integer inequality make the polynomial at this first contact strictly less than its assigned value, a contradiction. This uniformly bounds the root polynomial at \(x\) for all sufficiently large \(L\). For any size \(n\), choose \(L>100+2n\) so all plane animals of size \(n\) in the anchored class inject into this torus. It follows that \(H(n)x^n\le q_0/Q\). Taking roots and the limit gives \(\lambda_H\le1/x\).

## Local reproduction

The upstream format check passed. The historical Docker re-run reproduced the exact interval on one CPU with 2 GB of RAM and no network. The runner reported 493 seconds and the verifier measured 492.817 seconds. The lower transfer had 21,242,395 live states. The upper certificate checked 1,315,424 rows and 7,348,946 branches, with the separate discount audit covering 1,367,332 branches.

On 2026-12-10 an internal audit regenerated the full lower witness on 21,242,395 states and independently checked 11,072 reduced-scale upper branches. The full production upper replay was not repeated in that audit. The 493-second Docker run above is the historical full replay of the same verifier. Platform replay and human scientific review remain pending.
