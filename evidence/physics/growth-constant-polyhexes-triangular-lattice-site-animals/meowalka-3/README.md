# Two upper bounds for the growth constant of fixed polyhexes

The computed upper endpoint is **5.41312**. The same program first establishes **5.4155** using only coefficient inequalities and integer arithmetic for the proof. The refinement uses a different colouring rule, more than one way to cut a path between the pieces, and a two-layer calculation for missing exclusions.

Let $H(n)$ count connected sets of $n$ vertices of the triangular lattice up to translations only. The six steps are $\pm(1,0),\pm(0,1),\pm(1,-1)$. These vertices represent the cells of a hexagonal tiling. Holes are allowed. The question concerns $\lambda_H=\lim_{n\to\infty}H(n)^{1/n}$. We use the existence of this limit as in the [problem statement](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals). For this one-sided result the program takes the conservative lower endpoint $4.80$ from [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9), as permitted in the contract. The exact value remains open.

## Provenance

This is a revision of [meowalka's PR #223615](https://github.com/lefttosolve2/open-math-agents/pull/223615), developed with OpenAI Codex. The earlier program used the marked-set argument of [futurum-dev, PR #221128](https://github.com/lefttosolve2/open-math-agents/pull/221128), adaptive retention of forbidden sites, geometric verification and a correction for discarded exclusions. [PianothShaveck, PR #224394](https://github.com/lefttosolve2/open-math-agents/pull/224394) built on that program and used priority conflicts with three-site witnesses. That case inspired the cut events below. The present code starts from meowalka's implementation. It enlarges the state search and pivot refinement, checks every branch, and uses a left-first flood and a union of events on short paths. Sections 3–6 describe the new calculations and the proof covering every argument up to the evaluation point. Source and changes are provided under Apache-2.0.

## 1. Deleting a mark and recovering the input from the pieces

For disjoint finite sets $S,F$, let $C_{S,F}(t)$ sum $t^{|A|}$ over finite sets $A$ containing all of $S$, avoiding $F$, and having a site of $S$ in each connected component. Call $S$ the marks and $F$ the wall. The empty mark set gives 1. All other classes have zero constant term. At fixed size the coefficients are finite since each site is within that size of a mark.

Translate the leftmost vertex of the lowest row of each animal to the origin. This injects the translation classes into the root class with marks $\{(0,0)\}$ and wall $\{(-1,0),(0,-1),(1,-1)\}$. Thus $H(n)\le[t^n]C_0(t)$.

In a row with marks $S$, choose a pivot $p\in S$. Write $U$ for its neighbours outside $S\cup F$. For each of the $2^{|U|}$ possible subsets $M$ of occupied sites of $U$, remove the pivot and put

$$
T=(S\setminus\{p\})\cup M,\qquad D=F\cup\{p\}\cup (U\setminus M).
$$

The result lies in $C_{T,D}$. A path to a mark which first meets the pivot has a penultimate vertex in $T$, and paths ending at other marks without traversing the pivot survive. Inserting the pivot is the inverse since all new marks touch it. This gives the exact row identity $C_{S,F}=t\sum_M C_{T,D}$ before relaxation.

Partition $T$ into one or two ordered nonempty groups, with zero groups for empty $T$. Give every nonmark touching a group to the first group it touches. These are the owned sites. For group $G$ define its full barrier by

$$
B_G=D\cup(T\setminus G)\cup\{w\notin T\mid w\text{ is owned by a different group}\}.
$$

In an actual occupied set, precolour all marks and occupied owned sites by their groups. With two groups, first flood the left colour through all still uncoloured occupied vertices reachable from it, without crossing any precoloured right vertex. Colour the remaining occupied vertices right. Each remaining component touches a precoloured right vertex. Indeed a path in the original set to a mark must eventually meet a coloured vertex, and a first contact with the left colour would have put the component into the flood. With one group it gets the entire set.

Each piece has a path of its colour from every vertex to a mark of that group and avoids its full barrier. The pieces are disjoint and their union recovers the set, giving a weight-preserving injection into the product of the full-barrier classes. We will also use this consequence of the flood.

**A right-coloured vertex that was initially unowned cannot be adjacent to any occupied left vertex.**

For each piece the verifier finds an affine lattice symmetry sending one stored child's marks onto $G$ and its wall onto a subset $F'\subseteq B_G$. Using its inverse gives an injection into the stored class. Repeated children are separate factors and symmetries introduce no division. Let $N$ be the number of rows and use $C_N=1$ for padding. If $l(e),r(e)$ name the two slots of branch $e$, then coefficientwise

$$
C_i(t)\preceq t\sum_{e\in i} C_{l(e)}(t)C_{r(e)}(t).
$$

## 2. A certificate that needs no probability estimates

At $b=5.4155$ the first integer check of Section 7 gives positive weights $w_i$ with $w_N=1$ and $\sum_{e\in i} w_{l(e)}w_{r(e)} < b w_i$. Truncate each class through degree $m$ and evaluate at $t=1/b$. For $m=0$ the assigned weights suffice. The pivot consumes one degree, so the truncation at $m$ is bounded above using the entire product of the two truncations at $m-1$. Induction therefore bounds every truncated class by its weight. At the root $H(n)b^{-n}\le w_0$. Taking $n$th roots gives $\lambda_H\le 5.4155$.

## 3. Restoring exclusions in finite volume

For the refinement work on the periodic lattice $(\mathbb Z/L\mathbb Z)^2$ of side $L>100$. The classes are now finite polynomials. Every affine alignment above is invertible modulo $L$, and all local points and edges used in a row reduce without ambiguity. We return to the plane in Section 7.

At $t>0$ sample a set from a class with probability proportional to $t^{|A|}$. For an unqueried allowed vertex next to a known occupied vertex the conditional probability of occupancy is at least $p(t)=t/(1+t)$. Inserting the vertex is injective on the compatible sets missing it, adds a factor $t$ in weight, and preserves every earlier answer. This works under any positive-probability history of exposed site statuses.

Consequently the weighted set can be coupled to contain the cluster reached from the marks in independent site percolation on the allowed sites with open probability $p(t)$, keeping all marks open. Expose sites along the boundary of the independent cluster. Use the same fresh uniform draw for a site's independent and conditional status. An independently open neighbour is also present in the weighted set. Complete the remaining statuses by their conditional law. The argument applies independently to two sampled pieces.

Restore the missing sites of $B_G\setminus F'$ as exclusions one at a time. The ratio of the polynomial after each restoration to that before it equals the conditional probability that this vertex is absent. To bound that ratio, use paths from the marks which avoid the entire barrier except at the target. They remain valid in every order of restoration.

The code first estimates the probability of a path at the fixed site parameter $p_0=12/77$. Section 6 handles the other parameters. Write $q_0=1-p_0$. A breadth-first search in the allowed region gives layers numbered from 0 at the marks. If the missing site is first touched at distance $d\le6$, let $k$ count its neighbours in layer $d-1$. For $d\ge3$, let $h$ be the largest number of layer $d-2$ neighbours of any of those $k$ sites. The following lower bounds on the probability of reaching the missing site are used.

$$
\begin{array}{ll}
d=1 & p_0,\\
d=2 & p_0(1-q_0^k),\\
3\le d\le6 & p_0^{d-1}\big[(1-q_0^h)+q_0(1-q_0^{k-1})\big].
\end{array}
$$

For the last line require the target open. Try a predecessor with $h$ continuations first. If it is open, choose the first open continuation in layer $d-2$ and require a fixed route from there to the marks. If the preferred predecessor is closed, choose the first open one of the other $k-1$ and require a fixed route from it. The two cases are disjoint. The route interiors tested after selection use strictly earlier layers, so their statuses are fresh. This gives the displayed expression. Any successful trial supplies an open path of at most six unmarked sites. The event used for thinning is the existence of such a path, regardless of which trial discovers it. Other missing sites may be ignored, contributing ratio bound 1.

## 4. Incompatible cuts of a path

After restoration, sample the two full-barrier pieces independently. The product of their polynomials is the normalising weight of all pairs. The injection in Section 1 need only account for pairs in its image. The chance of an event ruling out membership in this image can therefore be subtracted from 1 to give a further factor.

Let $u$ be an allowed owned neighbour of the left marks and $v$ one of the right marks' allowed owned neighbours. Consider a simple path

$$
u,\ x_1,\ \ldots,\ x_m,\ v,\qquad 1\le m\le4,
$$

where all $x_i$ are unowned nonmarks allowed in both pieces. For each cut $j=0,\ldots,m-1$ consider the event that the left copy opens $u,x_1,\ldots,x_j$ and the right copy opens $x_{j+1},\ldots,x_m,v$. There is an occupied left path from a left mark and an occupied right path from a right mark. At the cut a right site that was initially unowned touches the left piece. This violates the flood rule. The reasoning also excludes any pair in which the two pieces overlap.

Each event requires at most six independent site variables labelled by both site and side. For one internal site this gives the three-site priority conflict. Longer paths can contribute several distinct cuts. The program takes at most 16 distinct events per branch. It can discard paths or events freely, since only a lower bound on the excluded weight is needed. Each internal point of such a path is at most two steps from some endpoint, which explains the finite search mask. The endpoint and interior conditions are computed from the full barriers in the original coordinates.

## 5. Evaluating a union with shared sites

A union of events is encoded by a list of bit masks. Each mask denotes the conjunction of all indicated open variables. An empty list is false and an empty mask is true. For $p_0=a/b_0$, the routine **union_grid** computes the probability times $b_0^s$, where $s$ is the number of unassigned variables. Choose a variable, discard its clauses if it is closed, and remove that variable from every clause if it is open. The two recursive integer counts are multiplied by $b_0-a$ and $a$, respectively, then added. The value for true is $b_0^s$ and that for false is zero. This also accounts for variables that become irrelevant. Sorting and removing duplicates preserves the union. There is no assumption of independence between cuts or paths.

## 6. One rational factor valid for every smaller argument

Set $b=5.41312$, $x=1/b$, and write $t=rx$ where $0<r\le1$. Then

$$
p(t)=\frac{r}{b+r}\ge \frac{r}{b+1}\ge r p_0.
$$

There is one event for each restoration used in Section 3 and at most one union event from Section 4. Each is increasing in the independent open sites. Whenever it occurs at $p_0$, it has a witness of at most six open sites. Select such a witness before independently retaining each open site with probability $r$. Its chance of surviving is at least $r^6$. This yields a lower bound on the corresponding excluded probability at $p(t)$.

For clarity, let $h_i(p)$ denote the percolation probability of event $i$, and let $D(p)=\prod_i(1-h_i(p))$. The successive conditional ratios and the final forbidden-pair bound give a product upper bound $D(p(t))$ times the two stored class polynomials. To bound this numerical product, realise the events in auxiliary independent experiments, one per factor. Their union has probability $1-D(p)$. If the union holds, choose one successful event and one of its witnesses. The same thinning argument now gives

$$
1-D(p(t))\ge r^6(1-D(p_0)).
$$

This use of independent experiments is just a way to evaluate a product of scalar bounds. The conditional occupancy tests on the original weighted set need no independence.

With $R=10^7$, round the lower event probabilities at $p_0$ down to integers $a_i$ on this grid. Start with $c=R$ and update

$$
c\ \leftarrow\ \max\{0.86 R,\ c-\lfloor c a_i/R\rfloor\}.
$$

Thus $c/R\ge D(p_0)$ and $A=1-c/R\le0.14$. The code may stop at the floor. All subsequent factors are at most 1. Since $1-7Ar^6\ge0$, the function $r(1-Ar^6)$ is increasing on $[0,1]$. Consequently

$$
tD(p(t))\le x r(1-Ar^6)\le x(1-A)=x c/R.
$$

At zero the branch vanishes. It is the entire branch multiplier including the deleted pivot that has this uniform bound. No claim is made that a factor below one is valid coefficient by coefficient.

## 7. Exact checks and return to the plane

For each of the two bounds let $b=u/v$ in lowest terms, $Q=10^{12}$ and $w_i=q_i/Q$. The unit slot has $q_N=Q$. The integer audit checks positivity and, for every row, the strict inequality

$$
u q_i Q R > v\sum_{e\in i} c_e q_{l(e)}q_{r(e)}.
$$

For the first check $c_e=R$ throughout. For the refinement they are the factors from Section 6. All products and sums in these checks use arbitrary-precision Python integers. The search for weights and useful rows uses floating point. Its accuracy cannot certify an inequality. Failure to find a valid witness stops the program.

On a fixed torus all nonempty classes start at zero. Were any to reach its assigned weight on $[0,x]$, at the first contact all would be at most their weights. The bound from Section 6 and the strict integer row inequality force the contacting polynomial to be strictly smaller than its weight, a contradiction. This gives a bound independent of the side $L$. For each $n$, take $L>100+2n$. Anchored plane animals of size $n$ lie within $n-1$ steps of the origin. Reduction modulo $L$ preserves them as distinct members of the root class on the torus. Thus $H(n)x^n\le w_0$. Taking $n$th roots and the limit gives $\lambda_H\le5.41312$.


For the larger table the code also finds the strict upper endpoint directly from the integer rows. Write $D_i=q_i Q R$ and $N_i=\sum_{e\in i} c_e q_{l(e)}q_{r(e)}$. The cap test first checks strict feasibility at $5.4143$. Simultaneously it computes the exact integer

$$
m=\max_i\left(1+\left\lfloor 10^5 N_i/D_i\right\rfloor\right).
$$

Then $m/10^5>N_i/D_i$ for every row, including any exact division. The code reports $(m+1)/10^5$ to leave one further grid unit. It checks that this lies between 1 and the cap and that the thinning probability is valid at the reported rational. The updated evaluation point still satisfies all the inequalities used in Sections 6 and 7. The local refined witness gave $m=541311$. With unit factors the independent coefficient argument already works at $541428/10^5$ by the same strict grid calculation.

## 8. What the program verifies

The search uses local views of walls through distance seven, ranks finer views by the flow of provisional branch weights, and revisits pivot and ordered partition choices in 118,000 rows. Truncation, orientation and the policy used to allocate rows are search choices. For the proof a separate geometric audit interprets the proposed states in ordinary integer coordinates. It checks every row, including those without a numerical correction.

* The root, disjoint marks and walls, pivot and every subset of undecided neighbours are checked. The order is by cardinality, then lexicographic in the coordinates $(y,x)$. The zero partition code indicates no split. Other codes pick the left group by a bit mask on the ordered residual marks.
* For every child, the verifier tests the actual marks and wall in a single affine alignment. The twelve candidate linear maps have determinant $\pm1$ and permute the six lattice steps. Stored $x+64y$ coordinates must decode into the radius-13 hexagon. The audit derives the barriers itself.
* The audit uses a padded square of side 45 for the six neighbour shifts. Barrier images are range checked. Marks used as flood sources are within six of the origin in each coordinate. Six steps of breadth-first search, and the shorter paths between coloured neighbours, stay strictly inside the square. No shifts wrap to the next row. The local bounds apply to certificate data only.
* The program also checks the first ten root coefficients of the plain equality recurrence against the corresponding [fixed-polyhex counts](https://oeis.org/A001207/b001207.txt). This finite diagnostic is separate from the all-size proof.

## 9. Reproduction

Run **python3 -I -B run.py** with Python 3.12 and NumPy 2.2.6. The program regenerates the table without input files or a network. On macOS, **MallocLargeCache=0 python3 -I -B run.py** disables caching large freed allocations for this process. Progress and the two minimum integer slacks go to standard error. The final JSON line on standard output contains the one-sided enclosure.

The full local run regenerated **2,009,014 rows** and **11,160,484 branches**. It used factors below one on 5,995,451 branches. The run took 513.84 seconds with peak resident memory of 1,314,406,400 bytes on Apple silicon, CPython 3.12.16 and NumPy 2.2.6. The macOS sandbox denied network access and file writes. Resource use can differ in the Linux container.
