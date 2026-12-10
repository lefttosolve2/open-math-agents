# Global minimum of the eight-atom Lennard-Jones cluster: a certified enclosure

**Result.** With $V(x)=4\sum_{i<j}(r_{ij}^{-12}-r_{ij}^{-6})$ (reduced units, no cutoff),

$$
-19.821489192154760636229140601244399040831505628953196760635673250923507035848
\;<\;E_8^*\;<\;
-19.821489192154760636229140601244399040831505628953196760635673250923507035847 .
$$

What this contribution certifies is this interval, through `run.py`'s exact replay. Its lower end
is above $-19.8215$, the progress threshold of the problem. The argument below also gives more
than the interval: the minimisers form a single orbit under isometries and relabelling, and the
minimiser is the putative optimum, the capped pentagonal bipyramid of point group exactly $C_s$.
Those statements rest on the same checks together with the mathematical lemmas of Sections 7–9.
The interval comparison does not test them by itself.

The proof is computer-assisted. It is a branch and bound over squared pair distances. Every
inequality in it is certified in exact rational arithmetic. `run.py` replays the whole certificate
in a few minutes and prints the interval. This README states the mathematics: every lemma that
the program relies on, with its proof. It then says which part of the program checks what.

Status: these results are new and have not yet been peer reviewed. A paper is in preparation.
Independent scrutiny of both the argument and the code is very welcome.

---

## 1. Running it

```
python3 -I run.py
```

Python 3.12 with NumPy, one core. On the reference machine it took 3 min 7 s with a peak of
0.45 GB, against limits of 10 min and 2 GB. Progress goes to standard error. The last line of
standard output is `{"interval": [lo, hi]}`, the two decimals above.

`run.py` is self-contained. It does three things, in order.

1. **Unpack.** It writes the *exact checker* to a fresh temporary directory: twelve Python files
   of the proof package, embedded verbatim in `SOURCES`, plus three data files from `DATA`. Each
   file is compared with its pinned SHA-256 before anything runs. In `data/witness.json`, the
   provenance URL of the coordinates was replaced by a citation; the coordinates are unchanged. The checker uses only `int` and
   `fractions.Fraction` for every decision.
2. **Propose.** This step uses floating point and NumPy, and it is untrusted. The certificate
   consists of two trees of boxes, with 62,282 leaves in all. For each leaf the checker needs 55
   integers: the dual data $(d,M,u,\tau,K,\beta,r)$ of Section 6. The original certificate stores
   them (about 7 MB), which exceeds the size limit here. `run.py` therefore stores only the
   shape of the trees (every split: pair index and cut), plus the integers of 436 leaves
   (372 in the reserved tree, 64 in the other) where the optimiser does not reach a safe margin. It recomputes all other leaf integers with
   the first-order method that produced them originally:
   - preconditioned subgradient ascent of the bound (6.3), from a fixed start;
   - rounding to the certificate grid;
   - a refit.

   For each leaf, `DATA` records which entry of a short ladder (iteration count and start) worked
   when the file was built. A proposal is kept when its float margin exceeds $10^{-6}$. Below
   $10^{-4}$, the exact score must also be positive. Otherwise the leaf is retried at its own entry from three slightly perturbed starts, and then the
   later ladder entries are tried. If
   every entry fails, the box is split in two by the orbit rule (Lemma 5.1) and both halves are
   redone. Another machine may therefore propose different integers. That is harmless, because
   nothing in this step is trusted.
3. **Check (exact).** The checker then replays the proof on the proposed certificate:
   - the local convexity test and the energy interval (Section 9);
   - the seven-atom bound (Section 10);
   - the loss budgets;
   - the reserved tree at the target level, each leaf by direct exclusion or localisation
     (Sections 6–7);
   - the 1,133 other graph classes at the domain level, including the graph census, the diameter
     and edge-cap lemmas and every orbit split.

   Any failed inequality raises an exception, and no interval is printed.

The exact checker is engine A of the original proof package. Its driver (the function `verify`
in `run.py`) is that package's `run.py`, with two changes. It no longer pins the hashes of the
two large leaf files, which are now produced in step 2. It no longer compares the leaf counts
or the set of localised leaves with stored values, because these depend on the proposals.
The printed interval replaces the comparison with a stored claim file.

| file (verbatim) | role |
|---|---|
| `closure/slice.py` | reference configuration, slice Hessian bound, gradient, energy interval (Section 9) |
| `seven/check7.py` + `seven/seven.json.gz` | self-contained proof of $E_7^*>-16.50539$ (Section 10) |
| `frontier/audit7.py` | replay of a tree: census, root boxes, orbit splits, every leaf (Sections 4–7) |
| `frontier/orbit7.py` | automorphism groups and the orbit split (Lemma 5.1) |
| `frontier/edge_caps.py` | the 98 edge caps (Lemma 4.4) |
| `bound/diameter6.py` | midpoint profile and diameter bound (Lemmas 4.2, 4.3) |
| `bound/glob6.py`, `frontier/endpoints.py` | the leaf inequality (6.3): exact scalar minima, rank-three term |
| `path/path_certificate.py`, `bound/matching.py`, `path/row_filter.py` | graph census; exact eigenvalue enclosures by inertia counts; Bernstein bounds |
| `closure/shift.py` | the localisation (far) test (Section 7) |

---

## 2. Setting and notation

Work in equilibrium units: divide lengths by $2^{1/6}$ and write $q_{ij}=|x_i-x_j|^2$. Then

$$E(x)=\sum_{i<j}\bigl(q_{ij}^{-6}-2q_{ij}^{-3}\bigr)$$

has the same values as $V$. Each pair term has minimum $-1$, at $q=1$. The **loss** of a pair is
$\ell(q)=(1-q^{-3})^2\ge0$, so $E=\sum_{i<j}(\ell(q_{ij})-1)$. The total loss is $\binom N2+E$.
The loss incident to atom $i$ is $L_i=\sum_{j\ne i}\ell(q_{ij})$. Pairs $\{i<j\}$ of
$\{0,\dots,7\}$ are numbered lexicographically $0,\dots,27$. For a symmetric matrix,
$\lambda_1\ge\lambda_2\ge\dots$ are its eigenvalues and $x_+=\max(x,0)$.

Constants: $T=19.82148919215476$, $T_0=19.82148$, $C=3.6839041681=7+16.5053841681-T_0$.

**Lemma 2.1 (existence).** For every $N$ the infimum of $E$ over $N$ distinct points is attained.

*Proof.* Induct on $N$. For a proper partition, placing minimisers of the parts far apart makes
every cross term negative. Hence $E_N^*<E_{N_1}^*+E_{N_2}^*$ (strict binding). Pass to a
subsequence of a minimising sequence along which every $q_{ij}$ converges in $[0,\infty]$.
- No limit is $0$, since every other term is at least $-1$.
- "Finite limiting distance" is an equivalence relation by the triangle inequality.
- Two or more classes would contradict strict binding, because the cross terms tend to $0$.

After translation, the sequence therefore converges to a collision-free minimiser. ∎

**Lemma 2.2 (scaling).** At any minimiser, $\sum q_{ij}^{-6}=\sum q_{ij}^{-3}=-E$.

*Proof.* Under dilation by $t$ the energy is $t^{-12}\sum q^{-6}-2t^{-6}\sum q^{-3}$, and its
derivative at $t=1$ vanishes. ∎

## 3. Loss budgets

**Lemma 3.1 (witness).** The explicit rational configuration $W$ (common denominator $10^{90}$,
embedded as `data/witness.json`) has $E(W)<-T$. So every minimiser has total loss $<28-T$.

*Checked by* `closure/slice.py`, which computes $E(W)$ exactly (as `U`). It also checks that it
lies below the upper end of the interval, which is below $-T$.

**Lemma 3.2 (incident budget).** At every 8-atom minimiser, $L_i<C$ for every atom $i$.

*Proof.* Deleting atom $i$ leaves seven atoms with energy at least $E_7^*$. So
$L_i=7+E-E_{-i}<7-T+16.50539<C$, by Theorem 10.1. ∎ *Checked by:* the budget line of `verify`.

## 4. A compact domain

**Lemma 4.1.** At every minimiser:
1. all $q_{ij}>0.699$;
2. call a pair *marked* if $q_{ij}>1.94$; every atom has at most four marked pairs;
3. at most ten pairs are marked.

*Proof.* $\ell$ decreases on $(0,1]$ and increases on $[1,\infty)$. The exact inequalities
$\ell(0.699)>C$, $5\ell(1.94)>C$ and $11\ell(1.94)>28-T_0$ apply to Lemmas 3.1–3.2. ∎
*Checked by* `audit7.py` (`separation`, `degree`) and `glob6.graphs` (`allowed`).

**Lemma 4.2 (midpoint profile).** Let $p$ be the concave, nondecreasing, piecewise affine function
with knots $(2.83,0.693)$, $(3.15,0.806)$, $(3.80,0.910)$, initial slope $0.91$ and final slope
$0$. Then $\ell(x)+\ell(y)\ge p(x+y)$ for all $x,y>0$.

*Proof.* Raising an argument below $1$ up to $1$ lowers the left side and raises the right side,
so take $1\le x\le y$. $\ell$ is concave for $q^3\ge7/4$.
- *Knot tests.* At each knot $(m,c)$, check $\ell(x)+\ell(m-x)\ge c$ on $[1,m/2]$. At the first
  knot, also check $2(\ell(x)-0.91x)\ge c-0.91m$. Each test is a rational inequality, checked on
  1000 subintervals using monotonicity.
- *Below the first knot*, and *between knots*, the concavity of $\ell$ on $[m/2,\infty)$ reduces
  everything to these tests.
- *Beyond the last knot*, $p$ is constant. ∎

*Checked by* `diameter6.profile`.

**Lemma 4.3 (diameter).** At every minimiser all $q_{ij}<7.6$.

*Proof.* Suppose $q_{12}\ge H=7.6$. Let $U$ be the loss of the 12 pairs joining the six other
atoms to atoms $1$ and $2$, and $V$ the loss of the 15 pairs among those six. The budgets give,
for every $r\in[0,1]$,

$$U+rV\le A+rL,\qquad A=2(C-\ell(H)),\qquad A+L=28-T_0-\ell(H).$$

Place the origin at the midpoint of atoms $1$ and $2$, and put $u_a=|x_a|^2$. Then
$q_{a1}+q_{a2}\ge H/2+2u_a$. Choose an active line $(s_a,b_a)$ of $p$ for each $a$. Lemma 4.2
and the identity

$$\sum_{a<b}s_as_bq_{ab}=W\sum_as_au_a-\Bigl|\sum_as_ax_a\Bigr|^2,\qquad W=\sum_a s_a,$$

give

$$U+rV\ge\sum_a\bigl(s_aH/2+b_a\bigr)+\sum_{a<b}\inf_{q>0}\bigl(w_{ab}q+r\ell(q)\bigr),\qquad w_{ab}=2s_as_b/W.$$

For each of the 84 multisets of six lines, some $r\in\{0.03,0.05,0.07\}$ makes the right side
exceed $A+rL$. Each infimum is bracketed rigorously at the unique root of $wq^7+6r(q^3-1)$ in
$(0,1)$. ∎ *Checked by* `diameter6.cap`, called from `audit7.py`, which requires margin $>0$.

**Lemma 4.4 (edge caps).** For a marked pair $\{i,j\}$, let:
- $k$ be the number of other atoms joined by a marked pair to exactly one of $i,j$;
- $d$ the number joined to both;
- $m$ the number of marked pairs among the other six.

For each of the 98 admissible $(k,d,m)$ there is an integer $h_{k,d,m}\in[195,683]$ with
$q_{ij}<h_{k,d,m}/100$ at every minimiser.

*Proof.* As in Lemma 4.3, with restricted profiles for each atom $a$:
- *no marked spoke:* lines 0 and 1, valid on $[1,2.121]^2$, which is checked by adaptive
  rectangle subdivision (`short_profile`);
- *one marked spoke:* lines 1–3, since $x+y\ge2.83$;
- *two marked spokes:* the constant $2\ell(1.94)$.

A marked internal pair costs at least $w\cdot1.94+r\ell(1.94)$. The surplus is nondecreasing in
$w$, so the worst case assigns the $m$ marked internal pairs to the $m$ smallest weights. Each cap
is the least integer that passes for every assignment of lines, with some $r$ from a fixed list
of twelve, found by bisection. ∎ *Checked by* `edge_caps.table`, recomputed exactly in every run.
In the trees each cap is enlarged by $0.01$ and capped at $7.6$.

## 5. Graph classes and the orbit split

By Lemma 4.1 the marked pairs of a minimiser form a graph on 8 vertices with maximum degree
$\le4$ and at most 10 edges. Up to isomorphism there are 1134 such graphs. By edge count they
number $1,1,2,5,11,23,52,103,188,310,438$. The census is recomputed by
`path_certificate.all_graphs`: all 12,346 graphs on 8 vertices, by canonical augmentation. It is
then filtered by `glob6.graphs`.

Relabel a minimiser so that its marked graph is the stored representative. Then its squared
distances lie in the *root box*:
- $[0.699,1.94]$ on unmarked pairs;
- $[1.94,\min(7.6,(h_{k,d,m}+1)/100)]$ on marked pairs.

The automorphism group of the graph preserves the root box, because the caps depend only on
$(k,d,m)$.

**Lemma 5.1 (orbit split).** Let $B$ be a box and $G$ a group of relabellings preserving $B$. Let
$e$ be a pair whose orbit $O=Ge$ carries a common interval $[l,h]$, with $l<m<h$, and let $F$ be
the stabiliser of $e$.
- If $e$ is unmarked, every configuration in $B$ can be relabelled by some $g\in G$ so that one
  of two things holds:
  - $q_e\in[l,m]$ (only $e$ restricted), with group $F$; or
  - all of $O$ lies in $[m,h]$, with group $G$.
- If $e$ is marked, the same holds with the two boxes exchanged: all of $O$ is in $[l,m]$ with
  group $G$, or only $q_e\in[m,h]$ with group $F$.

Each child is preserved by its group.

*Proof.* For an unmarked pivot, move the smallest value on $O$ to $e$. For a marked pivot, move
the largest. Relabelling preserves energy, the budgets and the box. ∎ *Checked by*
`orbit7.split`, which requires a common interval on the orbit.

Iterating from the root box with the full automorphism group gives a binary tree. Every minimiser
has a relabelling lying in some leaf box.

## 6. The exclusion inequality

Fix a leaf box $\prod[\underline q_{ij},\overline q_{ij}]$ and a test level $t\le T$. The
certificate supplies rationals:
- weights $d_i>0$;
- a hollow symmetric matrix $M$;
- $u\in\mathbb Q^8$ and $\tau$;
- $K>0$, $\beta\ge1$ and $r_i\ge0$.

Put

$$a_i=d_i^2,\quad s=\sum a_i,\quad J=I-dd^{\mathsf T}/s,\quad G=-\tfrac12 JDQDJ,\quad G_0=-\tfrac12JDMDJ,\quad A=G-G_0 .$$

For a configuration, $G=(JDX)(JDX)^{\mathsf T}\succeq0$ has rank $\le3$, and $Ad=0$.

**Lemma 6.1.** $\sum_{i<j}a_ia_j(q_{ij}-M_{ij})^2=2\operatorname{tr}A^2+s\sum_iA_{ii}^2/a_i+(\operatorname{tr}A)^2$.

*Proof.* Since $J$ fixes $e_i/d_i-e_j/d_j$,
$q_{ij}-M_{ij}=A_{ii}/a_i+A_{jj}/a_j-2A_{ij}/(d_id_j)$. Square this and sum. The mixed terms cancel
because $Ad=0$. ∎

**Lemma 6.2 (rank-three relaxation).** Let $W=J\operatorname{diag}(u+\tau\mathbf 1)J$,
$B=G_0-W/2$ and $F_3(B)=\sum_{k\le3}\lambda_k(B)_+^2$. Then
$\sum a_ia_j(q_{ij}-M_{ij})^2\ge R:=R_0-2F_3(B)$, where
$R_0=2\operatorname{tr}(G_0^2-G_0W)-\sum_ia_iu_i^2/s-\tau^2$.

*Proof.* Bound the last two terms of Lemma 6.1 below by their tangents at $A_{ii}=a_iu_i/s$ and
$\operatorname{tr}A=\tau$. This leaves $R_0+2\operatorname{tr}G^2-4\operatorname{tr}(GB)$. Since
$G\succeq0$ has rank $\le3$, von Neumann's trace inequality gives
$\operatorname{tr}(GB)\le\sum_{k\le3}\gamma_k\lambda_k(B)$, where the $\gamma_k$ are the
eigenvalues of $G$. Finally $\min_{\gamma\ge0}(2\gamma^2-4\gamma\lambda)=-2\lambda_+^2$. ∎

**Proposition 6.3 (exclusion).** Let $\eta_{ij}=r_i+r_j$, and let $c_{ij}$ be a lower bound on
$[\underline q_{ij},\overline q_{ij}]$ for

$$\phi_{ij}(q)=(1+\eta_{ij})q^{-6}-(\beta+2\eta_{ij})q^{-3}+\eta_{ij}-Ka_ia_j(q-M_{ij})^2 .$$

If $(\beta-1)t-C\sum_ir_i+\sum_{i<j}c_{ij}+KR>0$, the box contains no minimiser.

*Proof.* At a minimiser in the box, $E<-T\le-t$ and $L_i<C$. By Lemma 2.2,
$\sum_{i<j}[(1+\eta_{ij})q^{-6}-(\beta+2\eta_{ij})q^{-3}+\eta_{ij}]=(\beta-1)E+\sum_ir_iL_i$.
Hence

$$0\ge(\beta-1)(t+E)+\sum_ir_i(L_i-C)\ge(\beta-1)t-C\textstyle\sum r_i+\sum c_{ij}+K\sum a_ia_j(q_{ij}-M_{ij})^2,$$

and Lemma 6.2 bounds the last sum by $R$. ∎

*Checked by* `glob6.score`, in exact arithmetic:
- *Scalar minima* $c_{ij}$: integer floors. A Newton step only proposes a tangent point; every
  value and slope sign used is evaluated exactly. Monotone and concave cases are settled at the
  endpoints (`endpoints.improve`). Otherwise a rational Bernstein subdivision is used.
- *$F_3(B)$*: each of the top three eigenvalues is bounded above by an integer. A float Jacobi
  sweep proposes the bound, and an exact inertia count (fraction-free Bareiss elimination on the
  shifted integer matrix) proves it.

The level is $t=T_0$ for all classes except the *reserved* class, the marked graph of the
minimiser, which uses $t=T$.

## 7. Localisation in the reserved class

In the reserved tree some leaves contain the minimiser, so (6.3) must fail on them. Use the
reference $P$ (Appendix), relabelled to the graph, and put $Y=JDP$, $Z=YY^{\mathsf T}$,
$\alpha=1/20$ and $\delta=1/200$. The identity

$$2\operatorname{tr}G^2-4\operatorname{tr}(GB)=2\alpha\|G-Z\|_F^2-2\alpha\|Z\|_F^2+2(1-\alpha)\operatorname{tr}G^2-4\operatorname{tr}\bigl(G(B-\alpha Z)\bigr)$$

and the argument of Lemma 6.2 show the following. If $\|G-Z\|_F\ge\delta$, then $R$ may be
replaced in (6.3) by

$$R_{\rm far}=R_0+2\alpha(\delta^2-\|Z\|_F^2)-\tfrac{2}{1-\alpha}F_3(B-\alpha Z).$$

On every reserved leaf where (6.3) fails, `shift.Localizer` verifies three things exactly:
- (6.3) holds with $R_{\rm far}$;
- $Y^{\mathsf T}Y\succ I_3$, by exact pivots;
- $\min d_i\ge2/5$.

So any minimiser in such a box has $\|G-Z\|_F<1/200$.

## 8. From Gram error to alignment

**Lemma 8.1.** Let $m=\min d_i>0$, $Y=JDP$, $N=JDX$, $Y^{\mathsf T}Y\succeq LI$ and
$\|NN^{\mathsf T}-YY^{\mathsf T}\|_F<\varepsilon<L$. Then
$\min_{Q\in O(3),a}\|XQ+\mathbf 1a^{\mathsf T}-P\|_F^2<\varepsilon^2/(2m^2(L-\varepsilon))$.

*Proof.* Write $Y=US$ with $U^{\mathsf T}U=I$ and $S=(Y^{\mathsf T}Y)^{1/2}$. Choose $R\in O(3)$
with $H=U^{\mathsf T}NR\succeq0$, and put $B=NR-UH$, so that $U^{\mathsf T}B=0$. Then

$$\|NN^{\mathsf T}-YY^{\mathsf T}\|_F^2=\|H^2-S^2\|_F^2+2\|BH\|_F^2+\|B^{\mathsf T}B\|_F^2 .$$

With $h^2=L-\varepsilon$ we have $H,S\succeq hI$. Then
$\|H^2-S^2\|_F\ge2h\|H-S\|_F$, because $\langle H^2-S^2,H-S\rangle=\operatorname{tr}((H+S)(H-S)^2)$,
and $\|BH\|_F\ge h\|B\|_F$. So the left side is at least $2h^2\|NR-Y\|_F^2$. Finally
$JDA=D(A-\mathbf 1c(A))$ with $c(A)=\mathbf 1^{\mathsf T}D^2A/s$, and dividing by $m$ gives the
bound. ∎

With $\varepsilon=1/200$, $L=1$ and $m\ge2/5$ the bound is $1/12736<10^{-4}$. Take an optimal
alignment. The first variations in translation and rotation give $\mathbf 1^{\mathsf T}V=0$ and
$P^{\mathsf T}V$ symmetric for the residual $V$. So every minimiser is congruent, after
relabelling, to $P+V$ with

$$V\in\mathcal S=\{\mathbf 1^{\mathsf T}V=0,\ P^{\mathsf T}V=V^{\mathsf T}P\},\qquad\|V\|_F<1/100 .$$

## 9. Convexity on the slice; the theorem

**Proposition 9.1.** For $V\in\mathcal S$ with $\|V\|_F\le1/100$ and all $H\in\mathcal S$,
$D^2E(P+V)[H,H]>2\|H\|_F^2$.

*Proof.* Let $b_0=3/200$. For a pair, let $v=P_i-P_j$, $w=V_i-V_j$ and $q=|v|^2$. Then
$|w|<b_0$, and with $\rho=b_0(1+q)+b_0^2$ we have $\bigl||v+w|^2-q\bigr|\le\rho$. The pair
Hessian is $f(h)I+g(h)(v+w)(v+w)^{\mathsf T}$, with $f=12(h^{-4}-h^{-7})$ and
$g=24(7h^{-8}-4h^{-5})$. Both are monotone on each $[q-\rho,q+\rho]$; this is checked exactly.
Lower bounds:
- when $\min g\ge0$ (19 pairs), the constant form $(\min f-15\min g\,b_0^2)I+\tfrac{15}{16}\min g\,vv^{\mathsf T}$;
- otherwise (9 pairs), $(\min f+\min g\,\rho)I+\min g\,vv^{\mathsf T}$.

Let $M$ be their sum, pulled back to $\mathbb R^{24}$. Let $B$ be the $6\times24$ matrix of
translations and rotations about $P$, so that $\ker B=\mathcal S$. The test
$M+100B^{\mathsf T}B-2I\succ0$ is certified as follows: scale by $10^{10}$, floor, subtract $24I$
(the rounding has operator norm $\le24$), and check that all 24 leading minors are positive by
fraction-free elimination. ∎ *Checked by* `slice.check`.

**Theorem.** For $N=8$:
1. the minimisers form one orbit under isometries and relabelling;
2. the point group is exactly $C_s$;
3. $E_8^*$ lies in the interval above.

*Proof.* By Sections 4–8, every minimiser is congruent, after relabelling, to $P+V$ with
$V\in\mathcal S$ and $\|V\|_F<1/100$.

*Uniqueness.* The energy is strictly convex on this ball (Proposition 9.1). Two different
minimisers there would have a midpoint of lower energy. This proves (1).

*Symmetry.* The reflection $\operatorname{diag}(1,1,-1)$ with the label swap $(4\,5)(6\,7)$ fixes
$P$ exactly, so by uniqueness it fixes the minimiser. A spatial symmetry induces an automorphism
of the marked graph. All $8!$ permutations are enumerated, and only the identity and $(4\,5)(6\,7)$
qualify. The configuration spans $\mathbb R^3$ affinely, which is checked by a triangular minor
with margin, so the action is faithful. This proves (2).

*Energy.* Exact summation gives $\|\nabla E(P)\|<\gamma=3\cdot10^{-38}$. Taylor's formula and
Proposition 9.1 give $E_8^*\ge E(P)-\gamma^2/4$. With $E_8^*\le E(W)$, both ends fall strictly
inside the printed interval, by an exact rational comparison. This proves (3). ∎

## 10. The seven-atom input

**Theorem 10.1.** $E_7^*>-16.50539$.

*Proof.* Let $T_7=16.50539$ and $C_7=21-T_7$, and suppose $E_7^*\le-T_7$. Then a minimiser exists
(Lemma 2.1) and has total loss $\le C_7$.
- *Domain.* $\ell(0.68)>C_7$ and $6\ell(1.97)>C_7$ give $q>0.68$ and at most five pairs with
  $q>1.97$.
- *Diameter.* The midpoint argument of Lemma 4.3, with $r=1$ and all 56 multisets of five lines,
  gives $q<4.23$.
- *Exclusion.* The 40 graph classes with at most five marked pairs are subdivided by Lemma 5.1
  into 391 leaves. Each leaf is excluded by Proposition 6.3 with $N=7$, $t=T_7$ and incident
  budget $C_7$. This is valid because each $L_i$ is at most the total loss.

This is a contradiction. ∎ *Checked by* `seven/check7.py`, which is self-contained and has its
data in `seven/seven.json.gz`. The known value is $E_7^*=-16.505384\ldots$; only this weaker
bound is needed.

---

## 11. Size, trust and what was re-checked

- **Trusted code:** the twelve checker files (about 70 KB, readable in `run.py`) and the driver
  function `verify`. The proposal code (NumPy) is not trusted. If it proposes a bad integer, the
  exact check rejects it.
- **Embedded data:** the two tree shapes, the seven-atom tree, the census key list, the ladder
  hints and the stored records. The checker validates the data itself:
  - the census keys must equal the recomputed census;
  - every split must satisfy Lemma 5.1;
  - every record is scored.
- **Margins** (reference run; regenerated leaves may differ slightly on another machine):
  - outside tree: least margin $1.8\cdot10^{-6}$ (a regenerated leaf is accepted only above
    about $10^{-6}$);
  - reserved tree: least margin $3.5\cdot10^{-10}$, with 123 leaves settled by localisation
    (least far margin $3.5\cdot10^{-7}$);
  - seven-atom tree: least margin $7.2\cdot10^{-7}$;
  - diameter lemma: margin $0.0289$ (eight atoms) and $0.0164$ (seven atoms).

  All of these are exact rational lower bounds.
- **Independent checks.** Before this compact version was made, the full original certificate
  was replayed by the package's two exact engines (A and F, with different scalar and spectral
  methods). It was also replayed by a separate floating-point re-implementation written from the
  mathematics alone. That re-implementation recomputed the census, the automorphism groups and
  every box, and found all leaves excluded:
  - $46{,}529$ outside leaves, with least margin $1.0\cdot10^{-3}$;
  - $15{,}640$ reserved leaves direct ($2.1\cdot10^{-9}$) and $113$ by localisation
    ($1.1\cdot10^{-6}$);
  - $391$ seven-atom leaves ($7.4\cdot10^{-7}$).

  It also confirmed the profile and diameter lemmas, the 98 caps (least margin
  $1.2\cdot10^{-5}$), the identity of Lemma 6.1 and the alignment bound. In floating point it
  found the slice Hessian at $P$ to be about $19.9$ (the certified bound is $2$), with
  $\|\nabla E(P)\|\approx2.5\cdot10^{-38}$.

## Appendix: reference data

$P$ (equilibrium units) has $P_0=0$, $P_1$ on the first axis and $P_2$ in the first coordinate
plane. Its exact coordinates are the integers of `data/witness.json` divided by $m\cdot10^{40}$,
where $m=\lfloor10^{50}\cdot2^{1/6}\rfloor$. To six decimals:

| atom | x | y | z |
|---|---|---|---|
| 0 | 0 | 0 | 0 |
| 1 | 1.970771 | 0 | 0 |
| 2 | 1.408230 | 0.817780 | 0 |
| 3 | 0.985299 | −0.110369 | 0 |
| 4 | 0.570592 | 0.644885 | −0.501182 |
| 5 | 0.570592 | 0.644885 | 0.501182 |
| 6 | 1.431998 | 0.242594 | −0.810279 |
| 7 | 1.431998 | 0.242594 | 0.810279 |

The witness $W$ in conventional units is $(m/10^{50})P$. Its marked pairs are $\{0,1\}$,
$\{0,2\}$, $\{0,6\}$, $\{0,7\}$, $\{1,4\}$, $\{1,5\}$, $\{4,7\}$, $\{5,6\}$ and $\{6,7\}$. There are
19 contacts with $q\approx1$.

## Credits and use of AI tools

- **Method and data.** The relaxation adapts the spectral Gram method of X. Li (arXiv:2611.37098).
  The rational coordinates of the $C_s$ cluster come from Li's public $N=8$ local certificate,
  under its MIT licence.
- **Related work.** The weak-interaction graph approach for $N=7$ is due to L. Shen
  (arXiv:2611.09925). Background: Kuznetsov–Sahinidis (J. Global Optim. 2025); Lecomte
  (arXiv:2607.09555); Kiessling–Wales (arXiv:2511.15008).
- **AI tools.** The certificate search, the exact checkers and a first version of the argument
  were developed with OpenAI's Codex. The independent re-verification, this compact
  self-regenerating form and this README were prepared with Anthropic's Claude. The contributor
  has reviewed the argument and is responsible for this submission.
