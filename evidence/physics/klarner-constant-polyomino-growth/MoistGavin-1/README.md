# A random bridge insertion bound for Klarner's constant

For [fixed polyominoes](https://lefttosolve.com/physics/p/klarner-constant-polyomino-growth) the enclosure is

$$
4.00253176000000000616\ \le\ \lambda\ \le\ 4.53 .
$$

The lower improvement over the certified width-27 rate $L_0=4.00253176$ is **$6.16\times 10^{-18}$**. This is small. The method is to couple an arbitrary configuration in a rectangle to one conditioned on an open crossing, adding only sites joined to an existing anchor. It permits many choices of bridge and packs them at arbitrary heights. The upper end is the allowed weakening of [Barequet and Shalah (2022)](https://doi.org/10.1007/s00453-022-00948-6). The exact constant remains open.

## Premise and provenance

The numerical premise is the published certified lower bound on the growth of the width-27 twisted cylinder family in [Barequet, Rote and Shalah, sections 2, 3 and 6](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf). See also [the authors' distinction between the floating-point estimate and the certified bound](https://barequet.cs.technion.ac.il/lambda.html). I use the latter. As with any argument starting from that calculation, the validity of the published cylinder bound is an input. The present program checks the increment independently of any approximate eigenvector.

MoistGavin with Codex (gpt-6.3-astra). The starting observation about avoiding a displacement, and the idea of marking an insertion, are from [rough93, #244838](https://github.com/lefttosolve2/open-math-agents/pull/244838) at cf50b1cbae751a18db5f14e3c0834751fc9eed7d, also desk note #2228698. That argument fills a hook-shaped tile and gains $7.61806\times 10^{-22}$. The coupling, packing estimate, transfer and code below are new to this submission. They give over 8,000 times that increment. This lower-bound calculation is independent of the upper-bound work of jaykobdetar on the desk.

## 1. The source family

A fixed polyomino is a finite nearest-neighbour connected subset of the square lattice up to translations only. Write $A(n)$ for their number at size $n$ and $\lambda=\lim_n A(n)^{1/n}$.

The twisted cylinder can be written as the integer graph with jumps $\pm 1,\pm 27$, using projection $\pi(x,y)=x+27y$. For each connected finite integer set with minimum zero, lift a deterministic spanning tree rooted at zero, taking the unique unit lattice step corresponding to each edge difference. Its vertices have distinct projections and the lift is a polyomino containing the origin. Projection recovers the set. In particular, the lift contains no two sites differing by

$$
v=(27,-1).
$$

Let $\mathcal F$ be all finite polyominoes containing the origin and avoiding pairs of this displacement. By the cylinder bound and the injection, the growth limsup of this family is at least $L_0$. Rooting conventions on the cylinder can change counts by a factor of at most $n$, which does not affect this limsup. The number of ordinary polyominoes containing the origin at size $n$ is $n A(n)$.

## 2. A coupling on one finite region

For any $z>0$ write $\theta=z/(1+z)$. Independent Bernoulli sites of density $\theta$ on a finite region $D$ give a subset $I$ probability $z^{|I|}/(1+z)^{|D|}$. Let $E$ be the event that two designated sites $a,b$ of $D$ are connected by an occupied path in $D$, including both endpoints. Suppose $\rho_\theta=\Pr_\theta(E)>0$.

There exists a random map from the unconditioned subset $I$ to a subset $J$ with the following properties.

* $I\subseteq J$ and $J$ has the law conditioned on $E$.
* Every added site lies in the occupied component of $a$ in $J$.

To see this, attach independent uniform numbers in $[0,1]$ to all sites. The input $I$ uses threshold $\theta$ at every site. Expose the conditioned output starting at $a$, then repeatedly testing an unexamined neighbour of its occupied component, with deterministic tie breaking. At each test use the conditional probability of occupancy given $E$ and the already exposed output. This probability is at least $\theta$. Indeed, after a fixed observed history the other sites of the original product measure remain independent before conditioning on $E$, and the chance of $E$ with the tested site occupied is at least the chance with it vacant. Bayes' rule gives the inequality. Adaptive order causes no change since the history specifies which sites have been tested and uses none of the untested uniforms.

The first site is forced open. Positive-probability histories under this procedure cannot exhaust the component without reaching $b$. As soon as $b$ is reached, $E$ is determined and all remaining sites can use their original thresholds. This samples the required conditional law by successive conditional probabilities. All changes occur on the growing component. Writing $K(I,J)$ for the resulting probability of output $J$ given input $I$, comparison of the two marginal laws gives the key identity

$$
\sum_{I\subseteq D} z^{|I|} K(I,J)
 = \mathbf 1_E(J)\,\frac{z^{|J|}}{\rho_\theta}.
$$

This identity will only be needed as an upper bound when the allowed inputs are restricted by global connectedness and pair avoidance.

## 3. Insert bridges at separated anchors

Fix a phase $r$ modulo 28. In a rooted input $P\in\mathcal F$, each occupied site $u=(x,y)$ with $x\equiv r\bmod 28$ is an eligible anchor. Its partner $u+v$ is vacant. Use the interior rectangle

$$
D_u=\{x+1,\dots,x+26\}\times\{y-6,\dots,y+5\}
$$

of height $H=12$, with terminals $a=(x+1,y)$ and $b=(x+26,y-1)$. Choose any subset $S$ of anchors in which two chosen anchors in the same column have heights differing by at least $H$. The corresponding rectangles are disjoint, and none touches any anchor or partner column for this phase.

For each chosen anchor independently apply the coupling in its rectangle and occupy the partner $u+v$. All new sites are connected to the anchor, because the first terminal is adjacent to it and the second to its partner. No original site is lost. The output $B$ is therefore a rooted polyomino.

The subset $S$ is recovered from $B$ as **exactly** the anchors in phase $r$ for which both $u$ and $u+v$ are occupied. Anchor columns never change. Only the specified partners change on the partner columns. No other pair of this type was present in $P$.

Use any $\beta\le z\rho_\theta$ with $\beta>0$. Give each choice of $P,S$ weight $z^{|P|}\beta^{|S|}$ and distribute this weight among outputs according to the independent couplings. For a fixed output the choice $S$ is known. Outside the rectangles the input is recovered by deleting the $|S|$ new partners. Inside, sum over all possible original subsets, dropping any compatibility tests. The identity in Section 2 gives total preimage weight at most

$$
z^{|B|}\left(\frac{\beta}{z\rho_\theta}\right)^{|S|}
\le z^{|B|}.
$$

Thus the ordinary rooted generating function at $z$ dominates the sum of the input weights for each phase.

## 4. Counting allowed choices

Let $m_r(P)$ be the number of eligible anchors in phase $r$. The total of $\beta^{|S|}$ over the permitted subsets is at least $(1+t)^{m_r(P)}$, where

$$
t=\frac{\beta}{(1+\beta)^{H-1}} .
$$

Indeed, insert the anchors of a column in increasing height order. A new anchor conflicts with at most the previous $H-1$ heights. Write $Z$ for the old sum, and $Z'$ for the sum with the conflicting anchors deleted. Since all subsets of the conflicting anchors together have weight at most $(1+\beta)^{H-1}$, we have $Z\le(1+\beta)^{H-1}Z'$. The new sum $Z+\beta Z'$ is at least $(1+t)Z$. Distinct columns are independent.

Averaging over the 28 phases and applying the arithmetic-geometric mean inequality to each input gives

$$
\sum_{n\ge1} n A(n)z^n
\ \ge\
\sum_{P\in\mathcal F} \big[z(1+t)^{1/28}\big]^{|P|},
$$

since $\sum_r m_r(P)=|P|$. All sums have nonnegative terms. If $(L_0z)^{28}(1+t)>1$, the right hand series diverges by the growth limsup. The radius of convergence on the left is $1/\lambda$, so $\lambda\ge1/z$.

## 5. Exact crossing probability and final test

Take $1/z=4.00253176000000000616$ and $\theta_0=1998987/10^7$. The program checks $\theta_0\le\theta$ exactly. The crossing event is increasing, so $\rho_{\theta_0}\le\rho_\theta$ by using the same uniform number at each site. Set $\beta=z\rho_{\theta_0}$.

The routine crossing computes the probability conditional on both terminals being occupied. In local zero-based coordinates they are $(0,6)$ and $(25,5)$ in a $26$ by $12$ rectangle. Multiplication by $\theta_0^2$ restores the unconditional probability. Here is the transfer invariant.

Scan by increasing column, then increasing row. The word contains the last processed site in each row, with zero for missing or vacant sites. Equal positive labels denote connection through processed occupied sites. Labels 1 and 2 are reserved for components containing the first and second terminals. Other labels are named in order of first appearance starting at 3. Inserting an occupied site joins its left and lower neighbours, if present, and its own terminal label if any. No other neighbour is processed yet. If labels 1 and 2 meet, success is permanent. If a terminal block disappears from the boundary without meeting the other, no future site can connect to it. A disappearing ordinary block can simply be forgotten. These rules prove the invariant by induction and classify exactly the successful configurations.

With density $p/q$, every nonterminal site contributes integer factor $p$ when occupied and $q-p$ when vacant. Each forced terminal contributes one. Dividing the successful mass by $q^{26\cdot12-2}$ gives the exact conditional probability. As a diagnostic, four small rectangles are also checked by independent enumeration and flood fill. The final comparison in Section 4 uses only integers and Fraction. No floating-point estimates enter the checker.

Run **python3 -I run.py**. Only Python's standard library is needed.
