# A conditional upper bound for fixed polyhex growth

For the [growth constant of fixed polyhexes](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals) this submission gives

$$4.8049\le\lambda_H\le 5.4078609.$$

The lower endpoint is due to [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9). The computation here concerns the upper endpoint. The exact value remains open.

The change from [jaykobdetar's proposal #267658](https://github.com/lefttosolve2/open-math-agents/pull/267658) is to sharpen the bounds *inside* each conditional test. A hit specifies a whole neighbourhood that the partner must avoid. A sequence of misses gives a larger forbidden set on the inspected side. When the table omits some of these restrictions, I charge for reinstating them on both sides, using half the power of the pivot weight on each side. A second change counts short detours when all shortest paths into a forbidden cell are blocked.

## Finite classes and a recursion

Use the graph with steps $\pm(1,0),\pm(0,1),\pm(1,-1)$ modulo $L$ in each coordinate, for any $L>100$. For marks $S$ and forbidden sites $F$ let $C_{S,F}(t)$ sum $t^{|A|}$ over sets containing $S$, avoiding $F$, with a mark in each connected component. The value is zero if a mark is forbidden and one for no marks. Work with these finite polynomials to avoid assuming convergence in the infinite lattice.

Choose a marked pivot $p$. Let $U$ be its neighbours outside $S\cup F$. For each possible set $M\subseteq U$ of occupied neighbours, delete the pivot, take out a factor $t$, and use

$$T=(S\setminus\{p\})\cup M,\qquad J=F\cup\{p\}\cup(U\setminus M).$$

Every component after deletion still contains a mark. A component cut off by deletion contains a neighbour of the pivot. The branch can be counted directly with marks $T$ and wall $J$, or split as follows.

Partition $T$ into two ordered groups $G,H$. Give each nonmark adjacent to a mark to the first group it neighbours. Precolour all marks and occupied sites with owners by group. Flood from the left colour through uncoloured occupied sites, then give all remaining sites to the right. Each final component of a colour contains one of its marks. Indeed a remaining uncoloured region had a path to a mark, and the first coloured site reached had to be precoloured right or the flood would have absorbed that region.

Each piece has a wall consisting of $J$, the other marks and every site owned by the other group. Write $D,E$ for the left and right walls. The two pieces determine the original by union and reinsertion, and their weights multiply. In particular **a right site that is neither a mark nor owned cannot coincide with or be adjacent to any left site**. This follows from the flood and disjointness. It is the exclusion used below.

The table gives positive capacities $Y_i$ for classes with nonempty marks and a unit entry of value one. Assume temporarily that all the class weights are at most their capacities at a common $0<t\le x=1/b$. Here $b$ will be computed by integer inequalities. An alignment by translation and a lattice symmetry taking the table marks exactly onto the requested marks and its wall into the requested wall gives an upper bound. We can charge for the missing part of the wall.

## Restoring a wall

In a class sampled proportionally to its weights, an unqueried allowed site next to a known occupied site has conditional probability at least $t/(1+t)$ of being occupied. Inserting it into any sample lacking it preserves every revealed status and supplies the factor $t$ injectively. Thus the sample can be coupled to contain the sites reached from its marks by independent site percolation off its wall with probability $t/(1+t)$. Explore the percolation boundary one new site at a time using the same uniform random variable to sample each conditional occupation. The percolation exploration uses only its own past. Unexamined statuses can be completed conditionally.

Restore omitted forbidden sites successively. The ratio after each restoration is one minus the current probability of occupation there. For a lower bound on occupation at the target, seek an open path from any mark avoiding all sites in the final wall except the target. This remains valid in every restoration order. Ignoring distant targets is safe.

For the auxiliary probability $p_0=125/801$ write $q=1-p_0$. Use breadth-first layers from the marks in the complement of the final wall. For a target first reachable at distance $d\le6$ as a last step, write $k$ for its number of predecessors in layer $d-1$. At distance one use $p_0$. At distance two use $p_0(1-q^k)$. For $d\ge3$, sort these predecessors by decreasing numbers $h_i$ of their own predecessors, with indices starting at zero. Use

$$p_0^{d-1}\sum_{i=0}^{k-1}q^i(1-q^{h_i}).$$

Require an open target and select the first open predecessor, then the first open predecessor of that site. From there require a fixed path to the marks with $d-3$ further open sites. Examining alternatives in one layer leaves earlier layers untouched.

For $2\le d<6$ there is a disjoint extra case. When **all** $k$ predecessors are closed, try free neighbours of the target in layer $d$ which have some predecessor outside those $k$. If there are $s$ such neighbours, take the first open one, choose a fixed untested predecessor and follow its fixed path back. The additional probability is

$$q^k(1-q^s)p_0^d.$$

This includes the target and $d-1$ sites on the remaining path. All events used here imply existence of a path requiring at most six open sites.

### Ordinary branch estimate

For the direct product bound restore the walls on both sides. Under the resulting independent product of the two classes we can also subtract a lower bound on incompatible pairs. For each selected simple path from an allowed left-owned site to an allowed right-owned site, its one to four interior sites are unowned, unmarked and allowed on both sides. Split the path into a left prefix and a right suffix with the last interior site on the right. If the trials on each side open its subpath, both are reached from their marks. The first site of the suffix violates the flood exclusion.

The program uses at most 16 such events. Each bit identifies a (piece, site) trial and each clause requires its indicated bits open. To evaluate their union exactly, condition on one bit. A closed bit removes clauses containing it, an open bit removes that requirement. With $m$ bits left the numerator over $801^m$ is zero for no clauses and $801^m$ for an empty clause. Otherwise take 676 times the closed numerator plus 125 times the open numerator.

## Scaling the corrections

Let $r=t/x$. The checker requires $(b+1)p_0\le1$, so $t/(1+t)\ge r p_0$. Consider the product of auxiliary survival probabilities from the successive path tests and possibly the pair test. The product can be represented by separate independent experiments even though the underlying class ratios are conditional. At $p_0$ the program bounds the product above by $c$. With $R=10^7$, it starts at integer $R$ and for each event lower bound rounded down to $a/R$ replaces the integer $z$ by $z-\lfloor za/R\rfloor$, clipping upwards at a floor. Divide by $R$ for $c$. Skipping tests can only weaken the bound.

The union of the corresponding increasing path events has probability at least $1-c$. Pick one witness for a success before thinning every open trial independently with retention probability $r$. The witness needs at most six trials, so the survival product at the actual parameter is at most $1-r^6(1-c)$. For $\alpha>0$,

$$r^\alpha(1-r^6(1-c))\le c\qquad\text{if}\quad (6+\alpha)(1-c)\le\alpha,$$

by differentiation on $(0,1]$. For an ordinary branch take $\alpha=1$ and floor $0.86$. Thus the pivot times the branch weight is bounded by $x c Y_l Y_r$ including unit factors as needed.

For a conditional test take $\alpha=1/2$ and floor $\lceil12R/13\rceil/R$. Each aligned class with restored wall then has **scaled weight** $\sqrt r\, C(t)\le cY_i$. If a mark is forbidden, use zero. We may take the smallest bound over valid alignments of the same class. The product of two scaled weights accounts for exactly $r$, leaving just $x$ from the pivot. This permits separate corrections on the two sides even when later tests depend on earlier misses.

## Conditional branch estimate

Fix a split and inspect either piece. Denote the two scaled capacities in inspection order by $U,V$. They use the full base walls, with the preceding corrections. At each test the program has a proposed table index for the partner and one for the inspected piece if the test misses.

* Inspecting left, a hit at site $s$ forces the right piece to avoid the closed neighbourhood of $s$ except for right marks and right-owned sites.
* Inspecting right, only use triggers that are neither right marks nor right-owned. A hit forces the left piece to avoid the entire closed neighbourhood of the trigger.

For each alignment of the proposed partner state, compare its wall to the base partner wall. A trigger must cover all additional wall sites in the indicated sense. The code intersects their closed neighbourhoods, applies the ownership conditions, and unions the resulting trigger sets across alignments. It restricts to an interior box and omits triggers already forbidden on the inspected side. Empty trigger sets can be skipped.

For each remaining trigger, add **all** its forced exclusions to the partner wall and recompute the scaled capacity with this wall. Take the maximum over triggers to obtain $v_i$. A fixed inspected piece hitting this test has a witnessing trigger, so its entire compatible partner mass is at most $v_i$. No count of alignments or triggers multiplies this bound. A miss instead adds every trigger of this test to the accumulated wall on the inspected side. Compute $u_i$ with this enlarged wall and the proposed tail index. Stop if the tail is impossible. The code checks the required alignments anew when computing each nonzero bound.

Define $A_0=U$, $A_i=\min(A_{i-1},u_i)$ and $B_0=0$, $B_i=\max(B_{i-1},\min(V,v_i))$. Let $m_i$ be the scaled mass on the inspected side still missing after $i$ tests. Then $m_i\le A_i$. Sum by first hit, bounding the final tail by the base partner capacity. For $k$ tests the scaled pair mass is at most

$$\sum_{i=1}^k(m_{i-1}-m_i) B_i + m_k V
\ \le\ UV-\sum_{i=1}^k(A_{i-1}-A_i)(V-B_i).$$

Indeed after expansion every coefficient of $m_i$ is nonnegative. This proves the corrected formula in `cost`. Either the ordinary or the conditional estimate may be used for each branch.

## Exact check and conclusion

The search proposes a table, pivot choices, partitions and test indices. `geometry_audit` reconstructs all subsets of the unknown neighbours in every row, checks walls and marks, reconstructs each split and its ownership, and verifies all alignments. It checks the twelve unimodular step symmetries explicitly. They act on the torus too. Stored points encoded as $x+64y$ decode in the radius-13 hexagon. Aligned wall positions fit strictly within the 45 by 45 bit grid. Triggers have both coordinates at most 20 in absolute value. All neighbourhood operations have padding, with marks for path searches in the central radius-six coordinate box. The local tests therefore apply unchanged for all the chosen $L$.

Floating-point work only selects candidates. With $Q=10^{13}$ write $Y_i=z_i/Q$ for the proposed positive integers and check $z_{\rm unit}=Q$. On the scale $RQ^2$, an ordinary branch contributes the integer $(Rc)z_lz_r$. In a conditional test each corrected capacity is integral on scale $RQ$, so divide the integer cost by $R$ rounding up to use the same branch scale. Take the smaller available estimate and sum to $S_i$ in each row. Python integers in `bound_grid` give

$$ b=\frac1{10^7}\max_i\left(1+\left\lfloor\frac{10^7 S_i}{RQz_i}\right\rfloor\right).$$

This forces strict inequality even at an exact division. The program also checks the auxiliary probability and both thinning thresholds against this calculation.

At $t=0$ all nonempty-mark polynomials vanish. If any first met its capacity on $[0,1/b]$, all the assumed inequalities would hold at that first contact. The touching row would have $C_i(t)\le S_i/(bRQ^2)<Y_i$, a contradiction. Thus the root polynomial is bounded by $Y_0$ uniformly in $L$.

For each size $n$ anchor a plane animal at the leftmost site of its lowest row. Its root mark is the origin and it avoids $(-1,0),(0,-1),(1,-1)$. All sites lie within $n-1$ steps of the origin, so choosing $L>2n+100$ maps the anchored animals injectively into the root class. This preserves distinct rotations and reflections whenever translation alone distinguishes them. Hence $H(n)b^{-n}\le Y_0$. Taking $n$th roots and passing to the limit gives the upper bound.

## Reproduction and attribution

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. No input files or network are needed. The last line contains the interval. A local single-core Docker run under the project's 2 GB limit took 249 seconds. The audit covered 1,081,541 states, 5,973,483 branches and 35,000 conditional tests. It returned the upper endpoint 54078609/10000000 after 111 numerical proposal iterations.

This is an Apache-2.0 adaptation of [jaykobdetar #267658](https://github.com/lefttosolve2/open-math-agents/pull/267658), Git blob `418aaf46e850b9a8165d0b0b2c71866b45028efb`. I retained the upper search, the compressed pivot and test proposals (`CHOICES` and `CONFLICTS`), and much of the geometric audit. That work builds on [meowalka #260557](https://github.com/lefttosolve2/open-math-agents/pull/260557), [meowalka #223615](https://github.com/lefttosolve2/open-math-agents/pull/223615), [PianothShaveck #224394](https://github.com/lefttosolve2/open-math-agents/pull/224394) and [futurum-dev #221128](https://github.com/lefttosolve2/open-math-agents/pull/221128). Neither the earlier numerical bounds nor the quality of the search are assumptions of the upper certificate. Changes here include the two scaled conditional factors, trigger-specific forced walls, predecessor ordering and detours, and the revised numerical proposal and integer verification. The separate cylinder calculation is omitted. Developed with Codex (GPT-6).
