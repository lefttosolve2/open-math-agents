# An exact lower bound for square-lattice site percolation

The computer-assisted certificate gives the lower bound
\[
\boxed{p_c^{\mathrm{site}}(\mathbb Z^2)\ge 0.560235.}
\]
The lower endpoint improves the 0.55855 bound of Xu v1 by 0.001685. The improvement comes from a two-sided bound on the hidden-state likelihood of a published sibling. The conditional comparison uses 32 exact inequalities in the complementary failure formulation. The Python certificate checks all 112 labelled inequalities directly from the hidden column states. [Xu v1](https://hexagonmath.org/2611.01212v1)

## Analytic certificate

Write \(q\) for the proposed lower bound and \(p=1-q\). Give each lattice site a column of two independent Bernoulli-\(p\) sites. The column graph has vertical edges, nearest-neighbor edges in each layer, and edges from the upper site of \(x\) to the lower site of \(x+e_i\), \(i=1,2\). Pin the root column to \(11\). Expand published successes breadth-first, breaking ties by parent expansion order, then same-sign bend, same-sign straight, and opposite sign. The root orders its children east, north, west, south and publishes all genuine connections. Each expansion permanently assigns every fresh neighbor. A published vertex with no fresh neighbor may be skipped.

At a nonroot vertex, call directions with the sign of the incoming step *majority* and the opposite direction *minority*. Exchange the layer labels for negative arrivals. In these coordinates the weak state \(01\) connects on a majority edge to child states \(01,11\). The strong states \(10,11\) connect to every nonempty child. At a strong sender with two genuine majority successes, publish both with probability \(1-2d\). Publish just child \(i\), with \(j\) the other child, with probability
\[
d+\delta\bigl(\mathbf1_{\{i=10\}}-\mathbf1_{\{j=10\}}\bigr),\qquad 0\le\delta\le d<1/2.
\]
When two majority slots are fresh and exactly one publishes, retain a genuine minority connection to state \(01\) in the **sender’s** coordinates with probabilities \(w,h\) at sender states \(01,11\), respectively. Publish all other genuine connections.

Put
\[
s=1-q^2,\quad D=q^2+ds,\quad
J=\frac{q}{D-\delta pq},\quad
\lambda=\frac{D+\delta p}{D-\delta pq},\quad
K=\frac1{1-2d},\quad B=\frac1q.
\]
A fixed public history determines the discovery tree and the fresh slots. The expansion order and skipped vertices impose no further hidden-state events once that history is fixed. Each never-published assigned column can appear only in its own assignment batch, so it can be integrated out within that batch. For a majority singleton, summing out the rejected sibling gives the factor \(D-\delta pq\) at a strong sender for published states \(01,11\) and \(D+\delta p\) for state \(10\). At a weak sender the factor is \(q\), and state \(10\) is inadmissible. Double publications factor into two genuine-success indicators and a sender factor. The majority record fixes the minority likelihood. Thus the likelihood is a product of local factors on the discovery tree, and unassigned columns retain their independent prior laws. An incoming publication treats receiver states \(01,11\) equally. Thus, after omitting the receiving subtree, the posterior weights are proportional to \((q,qv,p)\) on \(01,10,11\), with \(0\le v\le\lambda\).

### Two-sided sieve for descendant likelihoods

Before applying the incoming edge, write a published column’s descendant weights as \((qA,qW,p)\). Define
\[
F(x,y)=\frac{p+qx}{p+qx+qy},\quad H=\min(T,KT^2),\quad
L=\min\bigl((1+q)^{-1},F(T,B)\bigr),\quad A_{\max}=\max(B^2,K).
\]
For \(0<T\le1\), \(0<w\le h\le1\), assume
\[
1\le J\le B,\qquad T\le F(H,\lambda B),\qquad J(p+w)\ge p+h.
\]
Then at every finite public history,
\[
H\le A\le A_{\max},\qquad L\le W\le B,
\]
and \(A\ge T\) when the column had at most one fresh majority slot.

For the induction, a majority success gives a weak-to-strong likelihood ratio \(F(A',W')\) or \(F(A',\lambda W')\), both in \([T,1]\). Ordinary failures contribute \(B\), paired failures contribute \(J\), and a double publication contributes between \(KT^2\) and \(K\). A minority success contributes the factors \((a+wb,a,a+hb)\), where \(a=p+qA'\), \(b=qW'\). A minority failure contributes \((1-wp,1,1-hp)\). For unmodified records use \(w=h=1\) in these factors. The modified success can reduce \(A\), but the accompanying paired failure offsets it by the assumed inequality \(J(p+w)\ge p+h\). A modified minority failure can multiply \(A\) by at most \(B\) and occurs beside a majority singleton, whose ratio is at most \(J\le B\). This proves the upper bound \(A_{\max}\) as well.

The two strong states have identical majority factors. A nonroot expansion has at most one fresh minority slot, because its parent is already assigned. The minority child has at most one fresh majority slot. Indeed, for \(x-e_i\to x\to x-e_j\) with \(i\ne j\), its neighbor \(x-e_i-e_j\) was already assigned when \(x\) was discovered. Reversing both signs gives the other case. Therefore its descendant weights satisfy \(A'\ge T\) and \(W'\le B\). A minority success gives \(W\ge F(T,B)\), a failure gives \(1\le W\le B\), and an absent minority slot gives \(W=1\). A leaf or skipped vertex has the unit factors. This closes the bottom-up induction for any finite recorded subtree.

### Path updates

Choose \(0<M\le Z\le1\), and impose \(ph=(p+qZ)w\). Root messages have \(v=1\). A sign change gives \(v\ge M\) if
\[
M\le F(H,\lambda),\qquad w\ge M,\qquad
(qJT+p+q\lambda)M\le qJT\,w+ph.
\]
For an unmodified minority edge, the favorable states \(01,11\) have combined mass at least \(F(H,\lambda)\). For a modified edge, the majority singleton gives a side ratio \(A\ge JT\). The outgoing exceptional-state likelihood is \((qAw+ph)/(qA+p+qv)\). The last two inequalities give the claimed floor directly.

A sender with two fresh majority slots has a root or same-sign input by the geometric argument above. For a same-sign continuation with a paired failure, put \(X=p+qZ\). At \(v=Z\) the favorable and unfavorable weights, before the factor \(\lambda\) on the outgoing exceptional state, are
\[
(X,qJ),\qquad (X+phr,qJ(1+wr)),\qquad
(X-hp^2,qJ(1-wp)),
\]
for an absent, successful, or failed minority slot, respectively. Here \(r=b/a\). The balance identity makes the favorable fraction \(F(Z,J)\) in all three cases, and it increases with the incoming \(v\). If the other majority slot publishes, its ratio is at most \(U=F(A_{\max},L)\), by the two-sided descendant bounds. If it is absent, there is no majority side factor. In both cases unmodified minority evidence gives a ratio of at least \(L\) at state \(10\) relative to \(11\). The sufficient same-sign tests are therefore
\[
\lambda F(Z,J)\ge Z,\qquad F(LZ,KU)\ge Z,\qquad F(LM,1)\ge Z.
\]
Induction along the discovery path gives input intervals \([Z,\lambda]\) with two fresh majority slots and \([M,\lambda]\) otherwise. The bound \(U<1\) is the improvement in the double-publication row.

## Exact calculations and the dual bridge

The exact rational parameters are
\[
(q,d,\delta,\gamma,T,Z,M)
=(0.560235,0.05712620,0.05712620,0.765,0.30965125,0.48470422,0.425)
\]
and set
\[
w=\frac{\gamma}{1+(qZ/p)/(1+q^2/(sD))},\qquad h=\frac{(p+qZ)w}{p}.
\]
These choices also give \(q^2(w-\gamma)+sD(h-\gamma)=0\). At a fixed \(v\), the child-selection tilt cancels in each labelled singleton probability by exchangeability of the two fresh majority states. The latter identity cancels the changes in each singleton/minority-success mass from sender states \(01,11\). The same cancellation holds for minority failure.

Here is the finite calculation in terms of failed publications. Complementing the success vector maps increasing failure events to down-sets in the success vector. The majority slots are exchangeable, so it suffices to test the down-sets of \((j,a)\), where \(j\) counts majority publications and \(a\) is the minority bit. For \(m\) majority slots and \(k\in\{0,1\}\) minority slots, each such down-set has thresholds \(j\le b_a\) with \(b_1\le b_0\) when \(k=1\). Conditional on the sender, the majority count starts as \(\mathrm{Bin}(m,p)\) at \(01\) and \(\mathrm{Bin}(m,s)\) at \(10,11\). For \(m=2\) at a strong sender, move \(2ds^2\) from count 2 to count 1. When a minority slot is present, its success rate is \(p\) at \(10\) and \(p+\rho pq\) at the other states, with \(\rho=\gamma\) for \((m,j)=(2,1)\) and \(\rho=1\) otherwise. Mix these three laws with weights \((q,qv,p)/(1+qv)\). Compare every proper nonempty down-set with the product-\(q\) success law, whose count mass is \(\binom mjq^{j+a}p^{m+k-j-a}\). The comparison gap multiplied by \(1+qv\) is affine, so the two endpoints suffice.

The five shapes \((0,1),(1,0),(1,1),(2,0),(2,1)\) give \(1,1,4,2,8\) down-sets per endpoint. A skipped vertex produces the empty batch. The pinned root has an independent genuine-success bit of density \(s\) for each of its four children, and the certificate checks \(s>q\). Thus all expansion types are covered. All 32 nonroot tests passed. The smallest gap, for both majority slots failing at \(v=Z\), was
\[
\frac{1700229185093645430686598523}{20344772299067200000000000000000000}
>8.35\cdot10^{-8}.
\]
The three same-sign slacks exceeded \(1.16\cdot10^{-6}\), \(6.86\cdot10^{-6}\), and \(0.00155\), respectively. All other parameter and posterior tests passed. Direct enumeration of the four hidden states at each fresh site in both arrival orientations reproduced the minimum over 112 labelled comparisons.

**Finite to infinite.** Finite max-flow couples the published batch above product-\(q\) success bits. One can also couple the count pairs and use a common uniform ordering of the majority labels to lift to labelled bits. Sample comparison bits after publication from the coupling kernel. Conditional on the public history, earlier comparison draws add no hidden-site information because their kernels use only public records and independent randomness. Start with independent reserve bits and replace them only on assignment. Conditional on the past, the replacement batch has the same product law as its unused reserves and is independent of the remaining reserves. Before each adaptive replacement the unused reserves are independent of the history and of earlier replacement draws. The locations of the next batch are determined by the public history, so replacing those unused bits with a conditional product draw preserves the joint law of the full field at each step. Each coordinate changes at most once. Passing to the limit on each finite set of coordinates gives a product-\(q\) field with its root pinned open. If exploration stops, all neighbors of published successes have been assigned, so a comparison-open path from the root stays in the finite published cluster. Comparison survival thus forces an infinite genuine open column cluster. Unpinning costs a factor \(p^2\).

The map \((x,y,j)\mapsto(x-y,x+y+j)\), with \(j=1\) for the upper site, embeds the column graph in the eight-neighbor matching lattice \(S^*\). If \(q>p_c(S)\), the comparison field survives and forces percolation on \(S^*\) at \(p=1-q<p_c(S^*)\), by Russo’s identity \(p_c(S)+p_c(S^*)=1\). This contradiction gives the stated lower bound. [Russo’s matching theorem](https://doi.org/10.1007/BF00535742)

## Reproduction and scope

Run `python3 -I run.py` with Python 3.12. The program uses only the standard library and computes with exact fractions. It verifies the recursive parameter inequalities and both the compressed and direct labelled batch comparisons. It then prints the enclosing interval as JSON. The analytic argument above supplies the implication from the finite checks to the infinite-volume bound.

For the upper endpoint we use the refereed bound 0.666894 of [Oberly and Wierman (2024)](https://link.springer.com/chapter/10.1007/978-3-031-62166-6_9), as allowed by the [one-sided problem contract](https://lefttosolve.com/physics/p/square-lattice-site-percolation-threshold). The only new bound asserted in this submission is the lower endpoint. The exploration framework is based on [van den Berg and Ermakov (1996)](https://ir.cwi.nl/pub/1298), [Russo (1981)](https://doi.org/10.1007/BF00535742), and [Xu v1](https://hexagonmath.org/2611.01212v1).

Codex was used for the research and preparation of this certificate.
