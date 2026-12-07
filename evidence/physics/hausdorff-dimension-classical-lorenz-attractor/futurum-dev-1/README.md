# Hausdorff dimension of the classical Lorenz attractor

For the closure $\Lambda=\overline{W^u(0)}$ at $(\sigma,r,\beta)=(10,28,8/3)$ the certified interval is

$$
                 \boxed{\,2\ \leq\ \dim_H\Lambda\ \leq\ 2.073366969918\,}.
$$

The lower endpoint uses the published strict inequality $2<\dim_H\Lambda$. The upper endpoint uses Tucker's and Immler's computer-assisted results as specified below. The calculation certifies flight times, optimizes their average on the AFP return graph and encloses regular first hits a positive distance inside the coarse rectangle union. In particular it bounds the dimension of the **set**, including its closure and exceptional orbits.

| Certificate quantity | Value |
|---|---:|
| Section rectangles / directed edges | 800 / 4,990 |
| Distinct touching pairs | 798 |
| Lower and upper bounds on absolute normal speed in the section | 15 and 77 |
| C3 leaf tiles integrated / covered including symmetry | 5,441 / 10,882 |
| C3 tile integrations including replaced parent tiles | 5,883 |
| C6 regular rectangles checked / covered including symmetry | 399 / 798 |
| C6 upper leaf tiles / covered including symmetry | 999 / 1,998 |
| C6 upper tile integrations including parents | 1,199 |
| Certified section margin for regular returns | $\rho=2^{-12}=1/4096$ |
| C7 successor incidences from the two normal-form records | 396 |
| Smallest certified rectangle flight time | $71189/131072$ |
| Exact minimum cycle mean of the certified times | $1553287/2424832$ |
| Certified $\tau_*$ on the 18-place decimal grid | $0.640575099635768581$ |
| Upper endpoint, rounded upward | $2.073366969918$ |

Run `python3.12 -I -B -O run.py` in this directory with NumPy installed. The program embeds all 400 upper-branch records, reconstructs the other 400, and writes the interval as its final stdout line. It uses one computational thread, performs no network operations and requires no input files. Timing and independent checks appear below.

## 1. The theorem and its published inputs

Write $\phi_t$ for the flow. Use $(a,b,z)=(X_0,X_1,X_2)$ for the coordinates of the AFP theory and $(x,y,z)$ for the classical Lorenz variables. With $v=\sqrt{1201}$ the coordinate change is

$$
x=a+b,\qquad y=k_2a+k_3b,\qquad
 k_2=(9+v)/20,\quad k_3=(9-v)/20.
$$

Indeed $10(k_2-1)=(-11+v)/2$ and $10(k_3-1)=(-11-v)/2$. Substitution in the three equations gives precisely the AFP vector field in `Lorenz_Approximation`, at `lorenz_fas` and the interpretation `lorenz`. Its constant divergence is $-\kappa$, $\kappa=10+1+8/3=41/3$. The coordinate change is an invertible linear map and preserves Hausdorff dimension. The AFP section is $\Sigma=[-6,6]^2\times\{27\}$ **in $(a,b,z)$**. Let $R$ take the first positive hit of this closed section and let $\Gamma\cap N$ consist of the section points in $N$ which flow to zero without returning.

**Theorem.** Assume the published inputs H0 and H3 below for the bounded section $\Sigma$. Use C1–C2 for the geometry and transversality, C3–C4 for the flight times and potential, and C6–C7 for the regular return margin and normal-form successors. C5 rounds the resulting numerical endpoint. Then

$$
           \dim_H\Lambda \ \leq\ 2+
           \frac{\log 2}{\log 2+\kappa\tau_*}.
$$

Here are the geometric inputs. The role of interiors, first hits and closures matters for this theorem.

- **H0.** Use Immler, AFP entry *Lorenz Approximation*, `Result_File_Coarse.coarse_results`, `Result_Elements`, and `Lorenz_Approximation` at `Σ`, `Γ`, `N`, `results_at`, `ℭ`, `correct_res`, `lorenz_bounds_lemma` and `lorenz_bounds_lemma_asym`. For $x\in N\setminus\Gamma$, the return exists in $N$. Its derivative maps the union $C(x)$ of the incident double cones into $C(Rx)$ with a positive lower norm factor on cone tangents. The lemma takes **both** `NF` and `Ball (set results) correct_res` as premises. We use the published table verification, including the symmetry, under its normal-form hypothesis. `NF` is the `lorenz.flowsto` assertion from `cube_entry` off $\Gamma$ to `cube_exit` through `large_cube`, including tangent information. Tucker §§2.2, 3, 4.9 supply the normal-form passage. This package does not rerun Isabelle or the normal-form proof.
- **H3.** If returning $x_k\in N$ converge to $x\in\Gamma\cap N$, every accumulation point of $Rx_k$ is one of $p_+,p_-$, the first section hits of the two branches of $W^u(0)$. These hits refer to the bounded $\Sigma$ and are interchanged by the symmetry $S(a,b,z)=(-a,-b,z)$. Membership of these hits in the AFP set $N$ is proved in §2(a). The cited cusp input is the geometric return property in Tucker, *A rigorous ODE solver and Smale’s 14th problem*, FoCM **2** (2002), 53–117, §§1.1 and 2.1, first bullet. For the actual local passage, Lemmas 3.11–3.13 in §§3.4–3.5.1 show that the exit time tends to infinity at the stable manifold and that the two transverse exit coordinates tend to zero. The regular outer passage continues each of the two limiting unstable-axis exits to its transverse section hit (§§2.3, 4.9). The passage estimates connect the geometric model to the ODE.

For the AFP data interface, `results = symmetrize coarse_results` appends one mirror per record. `ivl_of_resultrect` gives $[u-1,v+1]\times[s-1,t+1]$ divided by 256 for grid indices $(u,v,s,t)$. `mirror_result` maps these indices to $(-v,-u,-t,-s)$ and maps return limits $(A,B,C,D)$ to $(-C,-D,-A,-B)$. It keeps both angles, both expansion numbers and the normal-form flag. This preserves double cones under the half-turn. The decimal cone entries refer to the AFP's `Example_Utilities.ldec` and `udec` endpoint conversions imported by the data theory. For clarity, the only precision property of these imports needed by the angle audit is that their values on the listed angle literals differ from the exact decimal arguments by at most one degree. The check allows that entire error in either direction. Nonvanishing of the image tangent also follows from the local diffeomorphism below.

`return_of_res` calls `get_results` on the entire symmetrized list. It keeps $j$ when
$$
 A_i\le v_j,\quad u_j\le C_i,\quad B_i\le t_j,\quad s_j\le D_i .
$$
These are the **unpadded** grid indices. In `correct_res` the successor can depend on the tangent. For the position assertion it suffices to choose any vector in the nonempty cone of the current rectangle. Whenever $x\notin\Gamma$ belongs to that rectangle, it belongs to `sourcei_of_res` for either value of `invoke_nf`. Thus there exists a successor containing $Rx$. Continuing this choice gives a graph path for each finite true itinerary, even on shared rectangle boundaries. For a regular record, `invoke_nf = False`, its entire closed source is the domain in `correct_res` and every point returns. Thus $\Gamma\cap N$ lies in the two normal-form sources. The unique `True` record is number 222 if counting the first data record as 1. Write $N_{\rm nf}$ for its closed source and its mirror taken in union, and $N_{\rm reg}$ for the union of all 798 other closed sources. The planar set $N_\rho$ consists of points whose closed sup-norm ball of radius $\rho$ lies in $N$.

## 2. Passing between the flow and the AFP section

All sets in the section use its planar topology. Write $\mathcal R(B)=R(B\setminus\Gamma)$, $E_n=\mathcal R^n(N)$ and $K_c=\bigcap_{n\ge0}\overline{E_n}$. H0 gives $E_{n+1}\subset E_n\subset N$. We use the definition $\Lambda=\overline{W^u(0)}$ directly.

**Lemma (a).** The two first hits $p_\pm$ lie in $N$. The hit of index $j$ on either unstable separatrix, counting its first hit as index zero, equals $R^j p_\pm$ and belongs to $E_j$ for as long as it is defined.

1. C1 separates the upper and mirrored sources into disjoint compact sets. The verifier also checks that consecutive upper rectangles touch, so the upper union $U$ is connected. Its first and last rectangles are regular. Their entire successor lists belong to the mirrored and upper sets respectively, by the integer graph check. Both source rectangles return everywhere by H0.
2. The returning part of $N$ is relatively open and $R$ is locally continuous there. Indeed C2 gives nonzero normal speed at the start and at the returning point, C1 puts both strictly inside the section box and the compact middle of the flight avoids the closed section. The implicit function theorem continues the same first hit to nearby starts. If all of $U$ returned, $R(U)$ would be connected and meet both separated branches. Consequently its returning part is a nonempty proper relatively open subset of $U$. It has a boundary point in $U\cap\Gamma$ approached by returning points.
3. Compactness of $N$ gives a cluster point of their returns in $N$. H3 identifies it as one of the first hits $p_\pm$. Reflection preserves $N$ and interchanges the two unstable branches and their first hits, hence both hits lie in $N$. They lie in different branches by C1 and are transverse by C2. This establishes membership in the specific coarse table used by the program.
4. Starting from either first hit, H0 and the definition of first return identify the next hit at every returning point. A point of $\Gamma$ never returns and its positive orbit tends to zero. Induction gives the claimed formula and membership. The positive flight bound C3 rules out infinitely many returns in finite time.

**Lemma (b).** Every point of $\Lambda\setminus(\{0\}\cup W^u(0))$ belongs to $\bigcup_{m\ge1}\phi_{[-m,m]}(K_c)$.

1. Take a sequence on the separatrices approaching such a point $w$. Before the first hit the closure of each initial arc adds only the origin. A completed flight segment is compact. The closure of any final nonreturning flight adds only the origin by (a). Removing these possibilities and taking a subsequence puts the approximants on completed flight segments with indices tending to infinity.
2. Denote the initial and terminal hits by $u_j,v_j$. Both belong to arbitrarily deep nested $E_n$ by (a). Any subsequential limit of either family is in $K_c$. Write $a_j,b_j\ge0$ for the time of the observation from the start and to the end. If either sequence has a bounded subsequence, take limits of that time and the corresponding hits in compact $N$. Flow continuity gives $w$ as a finite positive or negative time image of a point in $K_c$.
3. It remains to exclude $a_j,b_j\to\infty$. Pass to a subsequence with $u_j\to u\in N$. The return from a returning $u$ would persist in bounded time for nearby starts, contradicting $a_j+b_j\to\infty$. Thus $u\in\Gamma$. Choose a sufficiently small closed neighborhood $V$ of the hyperbolic origin disjoint from $\Sigma$. The local stable and unstable manifold theorem gives a choice for which the only entire orbit in $V$ is zero and every negative semi-orbit staying in $V$ is on the local unstable manifold. Take $V$ so small that these local unstable arcs precede their first section hits.
4. For some fixed $t_0$, the orbit of $u$ stays in the interior of $V$ for all $t\ge t_0$. Starting at time $t_0$, the nearby trajectories must eventually leave $V$ before their terminal hits. Their first exit times $e_j$ measured from launch tend to infinity by continuity on each compact time interval. A subsequential limit of their exit points lies on $\partial V$ and its entire negative semi-orbit is in $V$. It is therefore on one of the two local unstable arcs, away from zero. Its forward orbit hits the interior of $\Sigma$ transversely at the corresponding $p_\pm$ by (a). Such a hit persists in bounded time from the nearby exit points. The first return from $u_j$ must occur by then, giving $a_j+b_j-e_j=O(1)$.
5. It follows that $a_j-t_0\to\infty$ and $e_j-a_j\to\infty$. Around the observation, every fixed bounded time interval now lies inside the stay in $V$. Continuity and closedness put the entire orbit of $w$ in $V$, forcing $w=0$, a contradiction.

**Lemma (c).** If $\dim_H K_c\le t$ with $t\ge0$, then $\dim_H\Lambda\le1+t$.

The two separatrices are countable unions of smooth compact curve pieces and the origin is a point. The flow is smooth and Lipschitz on compact time and initial-point ranges. It exists for all finite times since the cubic terms cancel in $d(x^2+y^2+z^2)/dt$, whose absolute value is bounded by a constant times $x^2+y^2+z^2$. Cover the product over each diameter-$r$ element of a cover of $K_c$ using $O_m(1/r)$ intervals of length $r$ in $[-m,m]$. This gives $\dim_H(K_c\times[-m,m])\le1+\dim_H K_c$. Apply Lipschitz monotonicity and countable stability to (b). This proof includes cusp orbits even when a first cusp hit has no backward section preimage.

## 3. Admissible curves, cuts and a finite domain

**C1–C2.** The exact rational angle tests in `geometry` check each interval and every pair of incident rectangles, even with each end moved inward by one degree for the overlap test. All actual angles have absolute value at most $65^\circ$. The interiors of distinct rectangles are disjoint, the two mirrored branches have no contact, and every rectangle is strictly inside the horizontal bounds of $\Sigma$. The section-speed test in `dot_bounds` encloses $xy-(8/3)27$ on every rectangle, including mirrors, giving $-77\le z'\le-15$. Thus both ends of each regular flight cross transversely. A compact middle subarc of a first flight avoids the closed section and has positive distance to it. The two short end pieces are controlled by transversality and the interior margin in the section box. These facts and the implicit function theorem give a smooth local first-hit map between open planar neighborhoods of each regular source and target. Reversing the short local construction gives its smooth local inverse. In particular $N\setminus\Gamma$ is relatively open.

Call a parametrized $C^1$ curve admissible when it lies in $N$ and its tangent is nonzero in $C(x)$. The curve can have open ends. Its $a$-derivative is continuous and never zero, hence has constant sign. It is a graph in $a$ with slope bounded by $\tan65^\circ$. Its length is bounded by $L=\operatorname{width}_a(N)/\cos65^\circ$. By H0 each connected returning component has an admissible image.

Here is why a single cut produces at most two components, regardless of the shape of the stable manifold in the grid. On a component between two cut parameters the image curve is connected and stays in one branch. At each end compactness and H3 put its cluster set in $\{p_+,p_-\}$. Bounded monotonicity of $a$ gives a one-sided limit, and the other coordinate has a limit by its Lipschitz dependence on $a$. Equivalently the nested closures of image tails have connected intersection. The two end limits have different $a$ coordinates by strict monotonicity on any interior subinterval. They would therefore be the two different cusp points. These belong to different disjoint compact branches by symmetry and C1, contradicting containment of the image and its limits in one branch. The cut parameters form a relatively closed set. Any third component of their complement would give a component with a cut parameter at each end. This proves the assertion for open, closed and half-open curves. Iteration gives at most $2^n$ admissible images of length at most $L$ per initial segment.

Set $W_{\rm reg}=\overline{R(N_{\rm reg})}$. C6 puts this compact set inside $N_\rho\subset\operatorname{int}N$ because $N_\rho$ is closed as the intersection of translations of the closed set $N$. Take any $y\in W_{\rm reg}$. A small planar ball about $y$ lies in $N$ and misses all the finitely many rectangles which do not contain $y$. Among the rectangles that contain $y$, every pair has positive cone-interval overlap. For real intervals the largest lower end and smallest upper end still differ strictly in the correct order, by applying the pair test to the two realizing intervals (or the single-interval test). Choose two distinct directions in that common interior and form a small closed rhombus centered at $y$ with sides in those directions, contained in the ball. Every point on its sides belongs to a rectangle containing $y$, and each such rectangle allows both directions. The sides are admissible. Finitely many rhombus **interiors** cover $W_{\rm reg}$ by compactness. Let $D$ be the union of the corresponding closed rhombi, contained in $\operatorname{int}N$. Its boundary lies in a fixed finite union of $J$ admissible segments. This argument constructs the domain without aligning the rectangular grid edges with the cones.

## 4. Area and boundary after many returns

Set $X_n=\mathcal R^n(D)$. We claim
$$
 E_2\subset D\cup\mathcal R(D),\qquad
 E_{n+2}\subset X_n\cup X_{n+1},\qquad
 K_c\subset\overline{X_n}\cup\overline{X_{n+1}} .
$$
Indeed write $q=R(y)$ with $y\in E_1\setminus\Gamma$. If $y$ belongs to a regular rectangle then $q\in W_{\rm reg}\subset\operatorname{int}D$ by C6. Otherwise $y$ is in a normal-form rectangle. It has a predecessor in $N\setminus\Gamma$ by $y\in E_1$. C7 excludes every normal-form predecessor, including contacts with the closed normal-form sources. Hence $y\in R(N_{\rm reg})\subset D$ and $q\in\mathcal R(D)$. Applying the monotone, union-preserving operation $\mathcal R^n$ gives the second inclusion. Taking closures of a finite union gives the third. No margin on returns *from* the normal-form rectangles is needed.

The first-return map is injective. If two first flights end at the same point, follow its unique trajectory backward. Unequal flight times would put the nearer starting section point strictly inside the longer first flight. Equal times give identical starts. This also proves injectivity of every iterate on its regular domain.

For a regular $n$-flight let $T_n$ be the total time and $P=D\phi_{T_n(x)}(x)$ the spatial derivative with the time held fixed. With section basis $e_1,e_2$ and vector field $F$ in AFP coordinates, the differentiated first-hit identity gives
$$
       D R^n e_i=P e_i+F(R^nx)\,\partial_i T_n .
$$
Take the determinant of these two columns and $F(R^nx)$. The two time-derivative terms disappear. Since $PF(x)=F(R^nx)$ and Liouville's formula gives $\det P=e^{-\kappa T_n}$, this determinant equals $e^{-\kappa T_n}F_z(x)$. Evaluating the same determinant with its first two columns tangent to the target plane gives $\det(DR^n|_{\rm section})F_z(R^nx)$. Consequently
$$
    |\det DR^n|=e^{-\kappa T_n}\frac{|F_z(x)|}{|F_z(R^nx)|}.
$$

By C3–C4, $\tau_i$ bounds a first flight from its entire source rectangle from below, and every edge $i\to j$ satisfies $\tau_i+g_j-g_i\ge\tau_*$. Sum along any compatible path of $n$ edges to get $T_n\ge n\tau_*-\operatorname{osc}g$. Put $A=\exp(-\kappa\tau_*)$. By change of variables and injectivity,
$$
       |X_n|\le |N|(77/15)\exp(\kappa\operatorname{osc}g)\,A^n .
$$
Here $|\cdot|$ denotes planar area. For measurability one can work on countably many smooth local charts of the open regular domain intersected with the closed $D$, partitioning overlaps into disjoint Borel pieces. Boundary pieces of $D$ are permitted in these charts.

Write $P_n$ for the **defined** forward iterates $R^j p_\pm$, $0\le j<n$, stopping a chain at a cut. The planar boundary satisfies
$$
 \partial X_n\ \subset\
 R^n(\partial D\text{ with its first }n\text{ cuts deleted})\ \cup\ P_n .
$$
To see the induction, approach a boundary point of $X_{n+1}$ by returns of $x_k\in X_n\setminus\Gamma$. Extract $x_k\to x\in\overline{X_n}\subset N$. If $x\in\Gamma$, H3 gives a cusp. Otherwise continuity gives the limit $Rx$. If $x\in\operatorname{int}X_n$, a small open regular neighborhood contained in $X_n$ maps to an open neighborhood of $Rx$, impossible at the boundary. Thus $x\in\partial X_n\setminus\Gamma$, and the induction hypothesis advances either a surviving boundary image or a defined cusp iterate. The base is $X_0=D$. This proof allows a later cusp iterate to encounter the cut again. Only $2n$ exceptional points are needed. The rest of the boundary is covered by at most $J2^n$ curves of length at most $L$ by §3.

## 5. The covering estimate

Consider the closed axis-parallel grid squares of side $r\le1$. Squares contained in $X_n$ have disjoint interiors and number at most $|X_n|/r^2$. Any other square meeting $X_n$ contains a boundary point by connectedness. An arc of length $\ell$ can be divided by arclength into at most $\lfloor\ell/r\rfloor+1$ pieces of diameter at most $r$. Each projects into intervals of length at most $r$ on each axis and meets at most nine closed grid squares, including grid contacts. A single exceptional point meets at most four. Since $N$ is bounded, the family of closed squares meeting $X_n$ is finite, so its union covers the entire closure. Thus the number for $\overline{X_n}$ is at most
$$
       C\left(A^n/r^2+2^n/r+2^n+n\right).
$$
Use the same grid for $\overline{X_{n+1}}$. Replacing $n$ by $n+1$ multiplies the displayed bound by at most a fixed constant for $n\ge1$, so the union covers $K_c$ at the same order. Use $r=(A/2)^n$. Then the first two terms agree and dominate the others up to a fixed factor. For $s>0$ the sum of $(1+s)$-powers of the diameters is bounded by
$$
       C' 2^n r^s=C'\left(A^s\,2^{\,1-s}\right)^n .
$$
The factor is less than one precisely for $s>\log 2/(\log 2+\kappa\tau_*)$. The covers have diameter tending to zero, so the Hausdorff measure in every such dimension $1+s$ vanishes. Section 2 now gives the theorem.

## 6. C3. Validated flights for complete tiles

The integrator works in classical $(x,y,z)$ coordinates. It reconstructs AFP horizontal coordinates for every section exclusion using
$$
 a=x/2+(20y-9x)/(2\sqrt{1201}),\qquad
 b=x/2-(20y-9x)/(2\sqrt{1201}).
$$
An affine coordinate change preserves bilinear interpolation of the four initial tile corners. This permits a small-error enclosure of the whole evolving tile, even when opposite corners move at different speeds.

**Partition.** All subdivision indices use integers in units of $1/8192$. The starting subdivisions are Cartesian products of adjacent intervals from the left endpoint to the right endpoint, clipping the last interval in each direction. `tiles` checks containment and the exact area sum in each source. `split_tiles` uses exact integer midpoints, checks the two midpoint identities and checks that the four child areas sum to the parent area. Cartesian ordering gives disjoint interiors and includes all seams. Every subdivision replaces its parent by all four children. The verifier also totals the final leaf areas independently for each of the 400 sources. Nine near-cut rectangles have refinement thresholds from scouting. These thresholds select work only. A leaf is credited exclusively with its own verified time, even if it misses its threshold. The cap is $150/128$ time units, which permits longer flights on the edges that limit the mean time. The Lorenz symmetry commutes with the flow and preserves the section, so each mirror tile has the same first-flight bound as its original.

**Picard tube and center Taylor step.** Time steps have length $h=1/128$. At the start of a step there are four numerical center points, one for each exact corner trajectory, with Euclidean error radii. There is also an error bound for the departure of the true tile from corner interpolation, described below. Their coordinate hull, expanded by the appropriate errors, gives a launch box $B$ containing the whole tile, the exact corners, and the four numerical centers. `picard` proposes $U$ and verifies the strict componentwise inclusion
$$
                  B+[0,h]\,F(U)\ \subset\ \operatorname{int}U .
$$
Failure enlarges the proposal or raises an error. A first-exit argument gives existence and confinement on the whole step since the polynomial field is locally Lipschitz and $U$ is compact. Two integral refinements starting from $U$ bound the auxiliary exact trajectory launched at each numerical center by replacing a range $V$ with $c+[0,h]F(V)$. These auxiliary trajectories give new numerical centers and their certified truncation errors.

For $p=8$, write $x_j=h^jx^{(j)}(0)/j!$, and similarly $y_j,z_j$. In normalized time $\theta\in[0,1]$, the recurrence multiplies each of
$$
 10(y_j-x_j),\qquad 28x_j-y_j-\sum_{k=0}^j x_kz_{j-k},\qquad
 \sum_{k=0}^j x_ky_{j-k}-(8/3)z_j
$$
by $h/(j+1)$ to obtain the next coefficients. `series` evaluates orders $0,\ldots,7$ at the numerical center and order 8 by the same recurrence starting on the refined tube. Taylor's theorem gives a polynomial enclosure with the latter interval as the coefficient of $\theta^8$, evaluated at a point which can depend on the component and on time. Interval Horner evaluation with $\theta\in[0,1]$ encloses the entire path. Setting $\theta=1$ encloses the endpoint. The midpoint of that endpoint box is a new center proposal. Its Euclidean distance bound to the box is recomputed outward in `enclose_center`.

**Error growth without repeated box wrapping.** For two solutions with difference $w$ and reference state $P=(X,Y,Z)$, the quadratic terms in $w\cdot(F(P+w)-F(P))$ cancel. The remaining quadratic form has matrix
$$
 \begin{pmatrix}
 -10&(38-Z)/2&Y/2\\
 (38-Z)/2&-1&0\\
 Y/2&0&-8/3
 \end{pmatrix}.
$$
Increasing the last diagonal entry to $-1$ bounds its largest eigenvalue by
$$
       \mu(P)=\bigl(-11+\sqrt{81+(38-Z)^2+Y^2}\bigr)/2 .
$$
Indeed the modified matrix has eigenvalue $-1$ in the direction orthogonal to its off-diagonal row in the last two coordinates, and the remaining two-dimensional eigenproblem gives the expression above. A reference path with defect $\|\dot P-F(P)\|\le d$ therefore gives the upper Dini derivative inequality $D^+\|w\|\le\mu(P)\|w\|+d$, also at $w=0$. For the whole step $\|w(t)\|\le G(\|w(0)\|+hd)$ with $G\ge\exp(h\max(0,\sup\mu))$. `growth_factor` obtains an upper bound $0\le u<1/2$ on the exponent and uses
$$
          e^u \le (1-u+u^2/2-u^3/6)^{-1}.
$$
Taylor's theorem for $e^{-u}$ gives the inequality, and the program checks positivity of the rounded-down denominator. Applied to an exact corner and its auxiliary exact center trajectory, this gives a step-wide corner excursion $G r$ from the latter ($d=0$). At the endpoint the code adds the newly computed center truncation/rounding radius. Thus corner errors persist as Euclidean radii across steps.

**Interpolation of the interior.** Fix a tile parameter and let $\lambda_j\ge0$, $\sum_{j=1}^4\lambda_j=1$, be its fixed bilinear corner weights. For the four true corner trajectories $U_j(t)$ use $P(t)=\sum_j\lambda_j U_j(t)$. At launch the true initial point is exactly $P(0)$. At later times the defect $\dot P-F(P)$ has components $0,-\operatorname{Cov}_\lambda(x,z),\operatorname{Cov}_\lambda(x,y)$. If simultaneous corner-coordinate spans are bounded by $s_x,s_y,s_z$, then
$$
 d\le \tfrac14 s_x\sqrt{s_y^2+s_z^2}.
$$
For any weighted values in an interval of length $s$, their variance is at most their mean squared distance from the interval midpoint, at most $s^2/4$. Apply Cauchy–Schwarz to the covariance.

For each coordinate `step` takes the hull over the four auxiliary centers of **each** Taylor coefficient, including the interval remainder. At a common $\theta$, its difference between corners is bounded by the sum of the widths of these hulls since $0\le\theta^j\le1$. Twice the largest step-wide corner excursion accounts for the difference between the auxiliary and actual corners. This proves the three spans used by the program. The hull of the four center path enclosures expanded by the largest corner excursion contains $P(t)$ for every tile parameter. Evaluate $G$ on this hull. If the interior interpolation error at the start was $e$, it is at most $G(e+hd)$ throughout and at the end. This is the next $e$. Together with the corner radii it gives both the full-step enclosure and the induction hypothesis for the next launch. The method carries four moving corner locations to propagate the distorted tile.

**First-hit exclusion.** A step is clear if the enclosed $z$ is entirely below or above 27, or an enclosed AFP horizontal coordinate is entirely outside $[-6,6]$. The implementation requires a horizontal margin of $1/1024$ in the latter test. Initially, consecutive enclosures with $\sup(xy-(8/3)z)<0$ are also clear because every trajectory starts at $z=27$ and is strictly below it at each positive time in this phase. Once this derivative test is lost it cannot be restarted. The four tests apply to the *whole* time interval. In particular a true upward crossing during certified positive time is outside the section by at least the stated margin. As a separate location check for the entire first rectangle, the verifier brackets an upward crossing in $[31/128,33/128]$ and proves $a<-6-21/128$ and $z'>0$ on both intervening steps. It checks strict descent initially, $z<27$ on steps 1 through 30 and $z>27$ on step 33 (zero-based).

On the first inconclusive step the code also tests prefixes $[0,\theta]$ by Horner evaluation on the hulls of the Taylor coefficients. It retains the same conservative full-step error pad. Bisection can credit only a prefix which passed a whole-interval test. A zero prefix credits no extra time. There are 1,024 subdivisions of a step, all exact dyadics. The minimum number of credited ticks over the covering leaves gives $\tau_i$ in units $1/131072$. There is no assumption on the fate of points after the last credited tick. This includes points of $\Gamma$ in the tiled initial data.

## 7. C4–C5. Exact graph and endpoint arithmetic

Let $w_i=131072\,\tau_i\in\mathbb Z$. For a proposed mean of $p/q$ ticks, a potential in units of $1/(131072q)$ is sought with
$$
                 h_i\le h_j+qw_i-p \qquad (i\to j).
$$
The zero-initialized synchronous Bellman–Ford relaxation takes minima with the current value. If it stabilizes the integers satisfy the inequalities. In a graph with no negative-cost cycle a least-cost path with arbitrary endpoint needs at most 799 edges (delete cycles), so 800 rounds suffice. First search with $q=10^6$ to bracket the minimum cycle mean. A minimizing simple cycle has at most 800 edges. Recover a candidate fraction with denominator at most 800 from the bracket midpoint, then recompute the potential at that fraction. The final verification converts entries to Python integers and checks **every** inequality. It also discards vertices without a remaining successor in the zero-slack graph for 800 rounds and checks that the remainder is nonempty, which guarantees a cycle. Summing on that cycle proves attainment. The exact optimum for the verified node times is $1553287/2424832$. For the theorem the code takes its floor on the 18-place decimal grid and checks the bracket in rational arithmetic. The same potential proves every inequality for this $\tau_*$, and the tight cycle rules out the next decimal on that grid. The potential in the theorem is $g_i=h_i/(131072q)$.

The endpoint calculation uses `Fraction`. For $u=1/3$,
$$
  \log 2=2\sum_{k\ge0}\frac{u^{2k+1}}{2k+1}
  \le 2\left(\sum_{k=0}^{19}\frac{u^{2k+1}}{2k+1}+
                  \frac{u^{41}}{41(1-u^2)}\right).
$$
The ratio $v/(v+\kappa\tau_*)$ increases in positive $v$. Substitute the rational upper bound for the logarithm, then take the integer ceiling at 12 decimal places. A final rational comparison checks the printed upper endpoint and its strict improvement on $67/32$.

## 8. C6–C7. A return margin for the regular sources

Let $N_\rho=\{q:q+[-\rho,\rho]^2\subset N\}$ in the AFP section plane. The calculation proves
$$
       R(N_{\rm reg})\subset N_{1/4096},\qquad
       R(N_{\rm nf}\setminus\Gamma)\cap N_{\rm nf}=\varnothing .
$$
Here $N_{\rm reg}$ is the union of the 798 closed regular rectangles and $N_{\rm nf}$ is the union of the two closed normal-form rectangles. The sets can share edges. C7 is the second inclusion. For each normal-form record, the program enumerates its actual successors and verifies that each closed **padded** successor is strictly separated in at least one coordinate from each closed padded normal-form rectangle. It checks 396 successor incidences across the two lists. H0 turns these exact rectangle tests into the asserted exclusion.

### 8.1 A time polynomial for the whole source tile

For C6 the program integrates each of the 399 upper regular rectangles over its entire first flight. Failed source tiles are quartered exactly and retried. Intermediate precision sufficient for C3 can lose the transverse position of a hit close to the boundary. C6 uses a tensor cubic in the two source parameters and a degree-ten polynomial in normalized step time. The four extrema $1,\tfrac12,-\tfrac12,-1$ of $T_3$ on each parameter axis give 16 nodes per tile. All source nodes are exact dyadics. Write $\mathcal L$ for the tensor interpolation operator. Its norm from the maximum nodal value to the supremum norm is at most 25, also for Euclidean vector values. In one dimension the nodal-to-Chebyshev coefficient rows, in the displayed order of the nodes, are
$$
 (1,2,2,1)/6,\quad(1,1,-1,-1)/3,\quad
 (1,-1,-1,1)/3,\quad(1,-2,2,-1)/6.
$$
The sum of their absolute row sums is $14/3<5$ and $|T_j|\le1$. Tensoring gives the bound. At launch the exact affine Lorenz coordinate transformation interpolates exactly, and the initial radius is 25 times the largest verified nodal conversion error.

Use $h=1/128$, $\theta\in[0,1]$ and $p=10$. For each node let $Y(\theta)=\sum_{k=0}^p c_k\theta^k$ with stored binary64 vectors as exact polynomial coefficients, and put $P(\theta)=\mathcal L Y(\theta)$ for the tile. The actual trajectory at each source parameter is compared with the corresponding $P$. The proposals in `nodal_jet` come from the scaled quadratic recurrence of §6. At each $k<p$, the verifier encloses the coefficient $h[F(Y)]_k$ from the stored $c_0,\ldots,c_k$ with directed interval arithmetic and bounds the **actual mismatch** $(k+1)c_{k+1}-h[F(Y)]_k$ in each coordinate. Let $L$ be the sum over $k$ of the maximum absolute mismatch over nodes and coordinates. For $m_k=\max_{\rm nodes,coords}|c_k|$, the omitted terms contribute at most
$$
      \frac{h}{p+1}\left(40m_p+
               \sum_{i=0}^p m_i\sum_{j=p-i}^p m_j\right)
$$
to the integral over $\theta$ of the maximum nodal component defect. Indeed the unsatisfied terms have powers at least $p$, the linear coefficient has absolute row sum at most 40, and the two nonlinear components contain one quadratic product each. Call $D_0$ this bound plus $L$.

### 8.2 Certifying the interpolation error between nodes

The difference between $\partial_\theta P$ and $hF(P)$ includes the nodal defect and the products which exceed spatial interpolation degree three. The nodal defect contributes at most $75D_0$ in integrated Euclidean norm, using the interpolation factor 25 and then the vector 1-norm. For the remaining difference only $xy$ and $xz$ matter.

The verifier transforms each time coefficient to tensor Chebyshev coefficients by the four exact rows above with interval endpoints. For coordinate $v$, axis $\alpha$ and degree $i$, let $M^\alpha_{v,i}$ be an upper sum of the absolute coefficient magnitudes over **all** time degrees and all degrees of the other spatial axis, with degree $i$ on $\alpha$. The following bounds the integrated product defect including its $h$ factor:
$$
  2h\sum_{\alpha=1}^2\sum_{i=1}^3 M^\alpha_{x,i}
       \sum_{j=4-i}^3(M^\alpha_{y,j}+M^\alpha_{z,j}).
$$
To verify it, expand a product using $T_iT_j=(T_{i+j}+T_{|i-j|})/2$. The absolute weights in this identity sum to one. A product stays exact under $\mathcal L$ if both degree sums are at most three. At the four extrema, a higher mode $T_d$, $4\le d\le6$, has the same values as $T_{6-d}$ because the nodes are cosines of multiples of $\pi/3$. Replacing a tensor mode by its interpolant thus changes its supremum value by at most two. The sum charges every term which can exceed degree three on either axis, allowing double counting. Finally $|\theta^k|\le1$. This proves the stated bound on $h(\mathcal L F(P)-F(P))$. With $75D_0$ it bounds the integrated defect of the reference polynomial; denote the result by $\delta$.

The spatially constant Chebyshev mode and the absolute sum of the other modes enclose $P$ throughout the step. At $\theta=0$ the analogous bound, expanded by the incoming error $e$, gives the full launch box. The verifier proves the strict Picard inclusion of §6 on this box. The Lorenz one-sided norm estimate of §6, applied along the reference polynomial, now gives
$$
       \sup_{\theta\in[0,1]}\|\phi_{h\theta}-P(\theta)\|
          \ \le\ G(e+\delta),
$$
where the left side compares the same initial parameter. This follows by integrating the differential inequality with the absolute defect under the integral. The bound $\delta$ applies to every prefix since it majorizes an integral of nonnegative magnitudes. At the endpoint the program encloses each nodal polynomial sum, takes a floating witness for the next nodal start and explicitly bounds its distance to that interval. An additional factor of 75 on the maximum component error encloses the change of interpolant at the step boundary. Induction covers every point of each closed tile through all credited and event steps.


### 8.3 Isolating the first hit and checking its planar box

`regular_batch` tracks each tile independently. Until an entire step lies strictly above $z=27$, every step must pass the all-times clearance test of §6, including the initial downward phase. A failure requests a smaller source tile. After the above-plane witness, every step whose path enclosure contains 27 undergoes event checking. The flight completes only after an entire later step is strictly below 27. Continuity gives a plane crossing for **each** initial point between these two witnesses. All earlier possible crossings of the bounded section have either been excluded or enclosed by the tests below. In particular all crossings between witnesses belong to the section wherever the plane is actually met. This proves existence and encloses the first return even if a time enclosure overlaps more than one possible crossing time. The C6 time budget is 256 steps (two physical time units).

For a candidate step the verifier forms three polynomials for
$$
                a-\lambda(z-27),\qquad b-\mu(z-27),\qquad z .
$$
The bounded dyadics $\lambda,\mu$ are chosen near the local ratios of horizontal to vertical speed. Any such slopes are valid because the first two quantities agree exactly with $a,b$ on the hit plane. This use of the plane equation retains the correlation between horizontal motion and event time. The coordinate change and subtraction on the nodal coefficients use intervals. The error radius of §8.2 is multiplied by at most $2+|\lambda|$, $2+|\mu|$ and 1 respectively, by the row norms of the linear functionals in classical coordinates.

`interpolation_matrices` inverts the degree-three Bernstein evaluation matrix at the four rational spatial nodes using exact fractions. For the time variable, the power-to-degree-$p$ Bernstein conversion uses entry $\binom{i}{j}/\binom{p}{j}$ in row $i$, column $j\le i$. This follows by expanding $\theta^j$ in the Bernstein basis. The verifier encloses every rational entry and explicitly sums interval products in the three basis changes. The Bernstein basis forms a nonnegative partition of unity on the parameter-time cube. The extrema of the resulting control coefficients therefore enclose the range on the **whole** cube.

If the enclosed $z$ excludes 27, the cube contributes no hit. Otherwise the two horizontal enclosures are snapped outward by floor and ceiling to units of $2^{-24}$. The exact containment test below either accepts the box or the verifier tries a dyadic subdivision in time or a source parameter. The axis is selected from the variation of the control coefficients. De Casteljau averaging produces the control nets on the two half cubes. Each child pair includes their common face. After at most 18 bisections along a path, or upon exceeding the per-tile work budget, an unresolved cube causes subdivision and **reintegration** of the physical source tile. A source-depth limit raises an error. The verifier credits a leaf only when every possibly hitting subcube from every required step passed. In particular, refining a time interval cannot skip over the first crossing.

For de Casteljau subdivision the code uses midpoint witnesses for the interval control coefficients and adds their verified maximum component errors to the pad. The initial witness magnitudes are checked below 4096. A binary64 midpoint $\mathrm{fl}((c+d)/2)$ stays within the endpoint range and has absolute error below $2^{-40}$ there, including underflow. Averaging is nonexpansive in the maximum norm. There are at most $18p=180$ successive averaging layers on a path. The extra $2^{-30}$ pad exceeds their combined roundoff. The final range extrema are widened outward.

**Exact union test.** Add $2^{-12}$ to all sides of the hit box in integer units, outward. All padded AFP rectangle edges are multiples of $1/128$. Mark the elementary $1/128$ cells tiled by these rectangles in a two-dimensional occupancy array. For a query interval $[l,r]$ of positive width, expressed in $2^{-24}$ units, its interior meets the interiors of cells with indices from $\lfloor l/s\rfloor$ through $\lceil r/s\rceil-1$, where $s=2^{24}/128$. Apply the same formula on the other axis. Reject a query that extends beyond the array. A prefix sum of the vacant-cell indicators gives the exact number of missing cells in the resulting index rectangle by four integer lookups. Zero proves containment. The grid subdivides along every AFP edge. Each open cell intersecting the query interior belongs to a full occupied closed cell, and taking the closure covers the query edges, seams and vertices. All tested hit boxes have positive width in both coordinates. Thus every closed sup-norm ball of radius $\rho=1/4096$ about any true hit in an accepted box lies in the given coarse $N$.

The source partition starts with each entire regular rectangle. Splits use integer midpoints in units of $1/(256\cdot2^{20})$. Each child area identity and the final area total for every one of the 399 sources are checked. The run accepted 999 upper leaves from 1,199 integrations. Maximum source depth was six. Symmetry supplies the other 999 leaves. The reported $\rho$ is a common certified lower bound on clearance.

## 9. Arithmetic, audits and reproduction

All interval endpoints use IEEE-754 binary64, round-to-nearest, correctly rounded basic arithmetic and square root, and gradual underflow. These are the floating-point platform assumptions. The elementwise interval operations widen endpoint addition, subtraction, multiplication, division and square root with `np.nextafter` in the required direction. Four rounded products suffice for interval multiplication because rounding is monotone and the selected extremes are widened. Min/max, absolute value and sign reversal are exact on the finite operands. Scaling used in one-sided code has nonnegative factor. Norms, convolution sums, span estimates, exponential majorants and denominators use explicit operations with the indicated rounding at intermediate steps. Separate NumPy ufunc calls materialize their results. Basis transforms use explicit interval products and additions. The accelerated positive sums in C6 have at most 256 nonnegative terms. Their first rounded sum (or cumulative prefix) is multiplied by $1+2^{-40}$, increased by $2^{-960}$ and rounded upward. For unit roundoff $u=2^{-53}$, any ordering of at most 255 binary additions gives relative error at most $255u/(1-255u)<2^{-44}$ apart from additive underflow. This bound follows by multiplying the individual factors $1\pm u$ along each summand's chain. The guard also covers the final multiplication and the additive allowance dominates 256 minimum-subnormal errors. All operand bounds are nonnegative. De Casteljau uses the absolute bound proved in §8.3. Other reductions on interval bounds are exact extrema. Unwidened floating computations that choose tentative widths or new centers are followed by independent inclusion or distance checks. Grid-unit conversions, mid-step fractions and the step length are exact powers-of-two scalings of small integers.

The irrational coordinate constants are bracketed by the integer square root of $1201\,2^{112}$ and its successor, scaled by $2^{-56}$ and checked by exact squaring. Endpoints for $k_2,k_3,1/(2\sqrt{1201})$ and $8/3$ come from rational arithmetic, including an exact check of the final binary64 brackets. No transcendental library evaluation enters the dimension comparison.

Every accepted Picard box is checked to lie in $(-256,256)^3$. C3 uses order eight and C6 uses a degree-ten time polynomial, both with scaled coefficients. As a crude range estimate with starting magnitudes at most 256, the exact coefficient recurrence is majorized by $b_0=256$, $b_{j+1}=(40b_j+\sum_{k=0}^j b_k b_{j-k})/(128(j+1))$, giving $b_j\le256\cdot3^j$ by induction. Even doubling this geometric base gives ample room for endpoint roundoff at the indicated order. More generally overflow, division by zero and invalid floating operations raise, including during proposal generation. C6 checks nodal coefficient magnitudes below 256 and Bernstein controls below 4096. Before converting hit bounds to signed integers it checks that scaling by $2^{24}$ stays below $2^{54}$ in magnitude. C6 source area counts per rectangle are below $2^{48}$. Widening encloses underflowed results as well. The audit checks binary64 format and preservation of subnormals. Grid indices fit easily in signed 64 bits, numerical tile corners are exact dyadics, and graph path arithmetic uses at most 800 edges of absolute integer cost at most $150\cdot1024\cdot10^6+1$, below $2^{47}$ in total. The decisive graph recheck and rational endpoint use arbitrary-precision integers.

The compressed payload retains every record, including both expansion fields, with a checksum of the normalized source lines. An independent offline replay script outside the deliverable compares the decompressed bytes directly with the supplied AFP text. The shipping audit integrates three tiny boxes from different parts of $N$ and compares a nonsymmetric interior point in each with a separate 55-digit Decimal RK4 implementation using 32 substeps per verifier step. It checks midpoint tube containment and endpoint enclosure for each of 12 successive steps. For C6 the same independent Decimal ODE solver follows three interior points from records 1, 221 and 400, including a neighbor of the cut. It brackets plane crossings in physical time, bisects them with fractional RK4 steps, and takes the first crossing inside the AFP box. On each accepted leaf containing the test point, its reference return must fall inside one of that leaf’s certified hit boxes before inflation. A second exact rectangle-edge sweep checks the inflated matched box by merging vertical intervals in every horizontal slab. These comparisons diagnose implementation errors. The enclosure proof uses the Picard, Taylor and error inequalities above. The first-rectangle crossing check, exact subdivision identities and tight-cycle audit exercise different parts of the certificate.

On arm64 macOS, Python 3.12 with NumPy, the final direct single-thread run under `/usr/bin/time -p` took 23.72 seconds real time (23.66 seconds user). A separate byte-for-byte replay took 23.08 seconds real time and measured 114.77 MiB peak resident memory for the verifier process. The BLAS/OpenMP thread limits are set before importing NumPy. The final stdout line is checked byte for byte against the following contents of `claim.json`.

```json
{"interval": ["2", "2.073366969918"]}
```

## 10. Prior work and scope

Leonov's classical upper estimate is $2.40131\ldots$. Tucker established the robust singular-hyperbolic attractor and its geometric return structure. Immler's AFP development gives formally verified return and cone estimates under its stated normal-form premise. Moreira, Pacifico and Romaña's work on Hausdorff dimension of geometric Lorenz attractors supplies the strict lower-bound context. Viswanath's numerical work on the classical attractor and Galatolo–Nisoli's rigorous investigations of measures and dimension for Lorenz-like systems provide related dimension estimates. The proof here uses the trapping set and all its admissible return images, with no substitution of a numerical invariant-measure dimension for the Hausdorff dimension of $\Lambda$.

The dynamical inputs that remain are Immler's return and cone results under the AFP normal-form premise and the cusp-limit identification H3 for the specified bounded first-return section. C6 and C7 supply the interior property used in the cover, directly on the embedded AFP table. The flow reduction in §2 uses those inputs and elementary smooth-flow and hyperbolic-equilibrium facts.

**Other open pull requests on this problem (claim values only).** Best competing upper claim $67/32$. Best lower claim $2.053$.

**Provenance supplied for this submission**

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
