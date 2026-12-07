# Sink exclusion for the classical Hénon map

**Theorem.** With $a=7/5$, $b=3/10$, no periodic orbit of least period at most **56** whose first coordinates all lie in $[-1.33,1.32]$ is attracting. In particular Hénon’s forward-invariant quadrilateral $Q$ contains no such sink. For the reciprocal least sink period in $Q$, including the convention for no sink, this proves
$$
                     0\le \theta \le \frac{1}{57}.
$$

Run `python3.12 -IBO run.py` with NumPy installed. The verifier builds its own tables, tests every remaining case and prints the exact claim on its last stdout line. It needs no input files. In the clean measured run (`/usr/bin/time -l`, arm64 macOS) it took **146.0 s wall**, **145.6 s user CPU**, with **880 MiB peak resident memory** (923,156,480 bytes); the one-core, 2 GB Docker sandbox of `tools/physics_run.sh` on the same machine needed 188 s. There is one numerical thread and no BLAS or LAPACK calculation in the verifier.

The hand argument reduces any hypothetical sink, including one with complex multipliers, to a marked cyclic word with a bounded rescaled tangent. The program checks the finite covering and terminal interval inequalities. It obtained 308 central boxes, 654,001 left extensions and 33,938 right extensions across all batches. At period 56, 736,460 pairs matched in bits and 687,350 passed the shared-coordinate test. Summed over all periods $1\le p\le56$ the cyclic check started from 1,894,330 boxes, made 193,605 splits, and closed every branch: 2,086,817 empty boxes, 634 exclusions from the marked tangent test, 477 coarse trace exclusions and 7 successful fine-grid checks. When the base box already incorporates the marked constraint, “empty” counts impossibility for that restricted box.

## A necessary condition at a marked phase

Use delay coordinates $(x_i,x_{i-1})=(x,y/b)$. A periodic solution satisfies
$$
10x_{i+1}=10+3x_{i-1}-14x_i^2 .
$$
Conversely such a cyclic sequence gives the orbit $(x_i,bx_{i-1})$. The formula uses the same variable wherever indices coincide, including at periods one and two. The projection of the stated closed quadrilateral onto the first coordinate is $X=[-133/100,132/100]$. Enclosing each coordinate separately in $X$ covers even orbits that leave the quadrilateral.

Here is the reduction that makes the calculation feasible. Write
$$
A_i=\begin{pmatrix}-14x_i/5&3/10\\1&0\end{pmatrix},
\qquad P=A_{p-1}\cdots A_0 .
$$
$P$ is conjugate to the derivative in the original coordinates. Suppose for contradiction that the orbit is a sink. Choose a possibly complex eigenvalue $\lambda$ of largest modulus and a nonzero eigenvector. The determinant identity gives
$$
\sqrt{3/10}\le r=|\lambda|^{1/p}<1.
$$
Transport that vector forward and backward. Its components at time $i$ have the form $(u_i,u_{i-1})$. Invertibility and periodicity imply $u_{i+p}=\lambda u_i$ at every integer time, even for a repeated eigenvalue. The sequence $r^{-i}|u_i|$ is periodic and has a positive maximum. Shift the origin to a maximizing phase and divide the complex solution by its nonzero value there. Taking real parts gives a real solution with $u_0=1$ and $|u_i|\le r^i$ for all $i$. This real solution need not itself be periodic.

Set $t_i=u_i$ for $i\ge0$ and $t_i=2^iu_i$ for $i<0$. Because $2r>1$, all $|t_i|\le1$. The tangent recurrence becomes
$$
t_{i+1}=d_i t_i+e_i t_{i-1},\qquad
(d_i,e_i)=
\begin{cases}
(-5.6x_i,1.2)&i<0,\\
(-2.8x_i,0.6)&i=0,\\
(-2.8x_i,0.3)&i>0 .
\end{cases}
$$
These decimals denote exact rationals. Every putative sink thus has a marked phase with a **two-sided bounded real tangent on every finite window and $t_0=1$**. Excluding a marked window excludes a sink whose maximum occurs there. To exclude the orbit we cover all possible marked phases. This argument replaces most individual derivative-product tests.

### Projective cone lemma

For completeness, the graph experiment used the following sufficient criterion. On a finite closed walk suppose each matrix takes the node's nonempty closed interval of projective lines into the next interval. Suppose the norm, with a positive scale attached to each node, grows by a factor at least $g_j>0$ on each represented vector and $G=\prod_jg_j>1$. The scales telescope. Iterating the return gives $\|P^nv\|\ge G^n\|v\|$ for any nonzero vector in the starting cone, so the spectral-radius formula gives $\rho(P)\ge G$. If the projective interval is a proper closed arc, its projective return is a continuous self-map of a compact interval, and the intermediate value theorem gives a fixed line. On that line the real eigenvalue has modulus at least $G$. The strip certificate below handles directions homogeneously and uses the necessary marked-phase condition directly. No experimental cone assignment enters the theorem.

## Outward enclosures of the base orbit

Coarse endpoints are integers in units $1/D$, $D=2^{22}$. Initial bounds round the rational endpoints of $X$ outwards. The two closed sign intervals meet at zero. A zero coordinate may take either sign. Bits are written in time order, oldest at the most significant position. A periodic orbit can be assigned a periodic bit sequence by making the same sign choice at every repetition of a phase.

For a triple with grid endpoints $[l_i,h_i]$, the minimum and maximum absolute grid coordinates are $s=\max(0,l_i,-h_i)$ and $f=\max(-l_i,h_i)$. Substituting $[s^2,f^2]$ into the recurrence bounds the next coordinate, and solving the same equality for the preceding coordinate bounds it as well. For example the lower grid bound on the next coordinate is
$$
\left\lfloor(10D^2+3D l_{i-1}-14f^2)/(10D)\right\rfloor.
$$
The preceding coordinate uses $(10Dx_{i+1}^{\rm grid}-10D^2+14(x_i^{\rm grid})^2)/(3D)$. Lower bounds always use floor and upper bounds ceiling. For the middle coordinate set $a=10D+3l_{i-1}-10h_{i+1}$ and $b=10D+3h_{i-1}-10l_{i+1}$. If $b<0$ the box is impossible. Otherwise the magnitude in grid units is enclosed by
$$
[\,R(\max(0,a)),\ R(b)+1\,],\qquad R(j)=\lfloor\sqrt{\lfloor jD/14\rfloor}\rfloor .
$$
The table is verified by squaring integers. A floating-point square root proposes a nonnegative integer $r$ for $v=\lfloor jD/14\rfloor$. The verifier checks finiteness and range before conversion, then requires $r^2\le v<(r+1)^2$ for every index. These two exact inequalities determine the table uniquely. Apply the chosen sign and intersect. An endpoint one unit outside the initial range suffices to represent a contradiction. Clipping more distant proposals to that sentinel only weakens the intersection. In a sweep each update preserves every solution, including when two of its arguments refer to the same indexed variable. Further work on a column already proved empty cannot affect another column.

Starting from the two one-letter boxes, extend each retained word by each bit. Require its length-$(k-1)$ suffix to be present, intersect prefix and suffix enclosures on their overlap, and sweep the internal triples four times. Delete a word only when a coordinate interval is empty. Induction proves the ordinary window table covers every genuine orbit segment of the tabulated length. Later extensions use the same overlap argument, the ordinary table and two open sweeps.

### Affine restrictions on adjacent base coordinates

The function `arc` also preserves every trajectory in its input box. Write $Dx_i=c_i+y_i$ with $c_i=\lfloor(l_i+h_i)/2\rfloor$, $|y_i|\le w_i=\max(h_i-c_i,c_i-l_i)$. Keep an affine restriction $y_{i-1}=(m/U)y_i+z$, $L\le z\le H$, with $U=1024$. Initially $m=0$ and the first coordinate supplies $[L,H]$. Put
$$
R=10D^2+3Dc_{i-1}-14c_i^2-10Dc_{i+1},\qquad T=3Dm-28Uc_i .
$$
The base recurrence gives
$$
10DUy_{i+1}=T y_i+UR+3DUz-14U y_i^2.
$$
If $|T|\ge2DU$, solve for $y_i$ and round the new slope to $m'=\lfloor10DU^2/T\rfloor$. The new offset contains $(-UR-3DUz+14U y_i^2)/T$, enlarged at both ends by $\lceil w_{i+1}/U\rceil$ for slope rounding. Taking $y_i^2\in[0,w_i^2]$ and reversing endpoint order for a negative denominator encloses it. Project both offset endpoints onto the range allowed by the two original coordinate boxes. This contains the intersection and keeps even an already impossible column bounded. For a small pivot simply reset the slope to zero and use the coordinate box. Save these restrictions, then traverse them backwards to bound $y_i$ from the current $y_{i+1}$. All floors, ceilings, resets and intersections are outward.

## The integer tangent-strip test

At a pair of consecutive times keep a homogeneous strip $|a t_i+b t_{i-1}|\le c$. Its initial form expresses a single coordinate bounded by one. For a past sweep from left to right, the next normal is proportional to $(b,e_i a-b d_i)$. The absolute bound before normalizing is $e_i c$. This follows by inserting the tangent recurrence. For a future sweep from right to left, pulling a strip back through the recurrence gives normal $(a d_i+b,e_i a)$ and the old bound $c$. No division by a tangent coordinate occurs.

Use the midpoint of the $x_i$ interval in $d_i$. The uncertainty enlarges the right side by $|b|\operatorname{rad}(d_i)$ in the past sweep and $|a|\operatorname{rad}(d_i)$ in the future sweep, since $|t_i|\le1$. The code multiplies these identities by $20D$ to get integers $A,B,C$. First floor both integer coefficients after division by 1024 and replace the right side by $\lfloor C/1024\rfloor+3$. The two coefficient errors cost less than two units on the bounded coordinate square. This keeps the subsequent multiplication within signed 64-bit range. With $S$ the normal scale and $n=\max(|A|,|B|)>0$, replace the normal by $(\lfloor AS/n\rfloor,\lfloor BS/n\rfloor)$. The right side $\lfloor CS/n\rfloor+3$ covers rounding of both coefficients and of the bound. The triangle inequality also permits capping it at the sum of the absolute values of the new coefficients. Thus even repeated chart crossings preserve the strip.

At the marked time set $t_0=1$. The past and future strips bound $t_{-1}$ and $t_1$ separately by intersecting $|Az+B|\le C$ with $[-1,1]$. If $A=0$ check $|B|\le C$; otherwise use sign-aware integer floor and ceiling. The remaining recurrence gives $x_0=(6t_{-1}-10t_1)/28$. Intersect its outward bound with the marked coordinate. Any empty result disproves that particular marked box. In the cyclic check the first passes use up to 16 times on each side. The last pass uses a full period on each side by repeating the base coordinates, since the marked-phase lemma holds on the whole lifted time axis.

## Covering all cyclic words by two overlapping windows

Start with the ordinary length-16 table. Mark position 7 (zero-based), then extend four times on the left and five times on the right in the order given in `main`. This builds the 25-coordinate central window $S$ with marked position 11. At each extension keep both symbols subject to the ordinary-window overlap and contraction tests. Every rejection must contradict an orbit equation, a sign constraint or the marked-phase lemma. At selected intermediate lengths, `refine` divides the widest of nine central coordinates into two **closed** halves, contracts, then takes coordinatewise hulls of retained boxes with the same bits. Every parent is covered by its two children. Taking a hull may introduce extra points. Grouping in finite batches can leave duplicate enclosures for a word, which is harmless.

For each batch of central boxes make independent copies and construct both the left extension $US$ and the right extension $SV$. Here $|U|=17$, $|S|=25$, $|V|=22$. Given any actual marked sink, fix its periodic sign choices. One central box contains it. Starting from that box, induction on extensions gives a left box containing its past coordinates and a right box containing its future coordinates in the same batch. All tests on these open segments use restrictions valid for the marked phase on that segment. Each completed long arm receives four rounds of affine restriction, tangent contraction and base sweeps, with additional closed subdivision and a final hull before joining. Growth of either side can therefore be shared by many different completions and periods.

* For $p\le47$, use the length-47 right box. A word of length $k>p$ is $p$-consistent exactly when its first $k-p$ bits equal its last $k-p$ bits. The comparison works for arbitrarily many repetitions. Fold coordinates with the same index modulo $p$ by intersection, and move the marked index modulo $p$. Every possible marked period-$p$ sink survives in some resulting box.
* For $47<p\le N$, the two words cover 64 consecutive phases. Put $m=64-p$. In addition to agreeing on $S$, the first $m$ bits of $U$ must equal the last $m$ bits of $V$. This is well-defined since $0\le m\le17$. The join key concatenates $S$ and these $m$ bits. Sorting the right keys makes each matching range contiguous. For a left row with $n_i$ matches, its pairs occupy the half-open interval $[\sum_{j<i}n_j,\sum_{j\le i}n_j)$ in the serialized list. The inverse search with `side="right"` visits every pair, including duplicates and runs of zero counts. All shared coordinate intervals, in both overlaps, must intersect. Concatenate the left word with the first $22-m$ bits of $V$ and use the intersections at identified positions to give one box of length $p$. Every true marked orbit supplies such a pair by the preceding induction.

No symbolic generating-partition hypothesis is used. In particular a least-period-$p$ orbit with a sign word of smaller period is covered. The search uses a mathematically necessary marked rotation. It never requires an orbit's symbolic period to equal its least period. This covers every possible sink; the output counts are boxes and matching words, and do not assert the existence of an orbit in each.

## Deciding the cyclic boxes

At each phase intersect with the central coordinate of its ordinary cyclic length-16 window; an absent window proves impossibility. The verifier combines cyclic sweeps, the repeated-window peak test, the following midpoint linearization and a derivative trace enclosure. It keeps both halves whenever it bisects. A box with all widths below eight coarse grid units can instead be checked at $2^{-40}$ resolution. The fine check repeats the linearization and trace test and uses closed bisections if needed. Rotating all coordinates together in that check preserves the cyclic equations and the trace. A failed pivot merely disables that contraction in its column. An unresolved depth or an unsplittable interval raises an exception.

For an interval box on a grid with denominator $G$, put $K=2G$, $c_i=l_i+h_i$, $w_i=h_i-l_i$ and $x_i=c_i/K+d_i$. Then $|d_i|\le w_i/K$ and
$$
-3d_{i-1}+(28c_i/K)d_i+10d_{i+1}
=(10K^2+3Kc_{i-1}-10Kc_{i+1}-14c_i^2)/K^2-14d_i^2.
$$
The right side lies between its constant part minus $14w_i^2/K^2$ and its constant part. This is an enclosure of solutions without any existence or uniqueness assumption.

For $p\ge3$, `cyclic_solve` eliminates all odd rows at once. Write a row as $a_i d_{i-1}+b_i d_i+c'_i d_{i+1}=f_i$. An invertible odd pivot gives $d_i=M_i d_{i-1}+Q_i d_{i+1}+T_i$ by division by $b_i$, with numerators $-a_i,-c'_i,f_i$. For an even row, substitution at the left removes its coefficient $a$ and creates a new left coefficient $aM$, adds $aQ$ to the diagonal and subtracts $aT$ from its right side. Substitution at the right creates $c'Q$ on the right, adds $c'M$ to the diagonal and subtracts $c'T$ from the right side. In an odd-sized cycle the last and first even rows already touch; their direct edge stays in place. Continue with the retained even rows. At size two, left and right refer to the same neighbor, so add the two off-diagonal coefficients in each row and apply Cramer's rule. Recover odd coordinates in reverse order from the saved relations. All formulas are interval inclusions for every solution. If a pivot or final determinant interval contains zero, the column is flagged and none of its tentative linear contraction is used. For periods one and two this optional contraction is skipped. Intersect the resulting outward grid intervals with the originals.

For any real $2\times2$ matrix of determinant $d$ with $|d|<1$, both eigenvalues are strictly inside the unit circle iff $|\operatorname{tr}|<1+d$. Indeed the two inequalities say that the characteristic polynomial is positive at $+1$ and at $-1$. Complex conjugate roots have modulus $\sqrt d<1$ and both polynomial values are positive. For real roots, positivity at $+1$ puts both on the same side of $+1$; they cannot both exceed $+1$ by the product bound. Positivity at $-1$ similarly places both above $-1$. The converse follows from the same two products. Equality at either endpoint precludes a sink. Here $d=(-3/10)^p$, so the stronger certificate $|\operatorname{tr}|\ge 1+(3/10)^p$ suffices at every period.

The trace code encloses the product of the matrices $10A_i$ with entries $(-28x_i,3;10,0)$, padding the time sequence with identity matrices. It combines adjacent products in a balanced tree with later times on the left. Trace is invariant under the delay-coordinate conjugation and under cyclic rotation of a matrix product. Thus separation from the open interval $(-(10^p+3^p),10^p+3^p)$ certifies nonattraction. Every terminal branch requires a separated trace or a proved contradiction. Initial cyclic boxes plus coarse splits equal the sum of the three kinds of coarse terminal and successful fine checks; the program checks this balance for each period. Taken together, the covering induction and the terminal certificates contradict the necessary marked-phase condition for every candidate sink of least period $p\le56$. If a sink exists in $Q$, its least possible period is therefore at least 57. Otherwise $\theta=0$ by definition.

## Arithmetic and failure behavior

The certificate uses single-threaded elementwise NumPy operations and Python integers. The sign search, all matching, the base sweeps, the affine restrictions and the projective strips use integer arithmetic exclusively. A ceiling division is the negative of a floor division with the numerator negated. The midpoint of two integer endpoints is rounded down for bisection and used in both children. The code computes the printed rational endpoint from the actual period loop limit.

The following bounds justify the fixed-width operations.

* All base grid endpoints, including the sentinels, have magnitude less than $1.34D$. A sweep's square and forward/backward numerators are evaluated in signed 64-bit arithmetic; their magnitudes are below $100D^2$. Endpoint sums and $10D+3l-10h$ fit signed 32-bit integers, and every nonnegative root-table index is below $30D$. After a linear contraction any nonempty column still lies in its input range. Empty columns are dropped before their bounds are used to certify a trace.
* In `arc`, the midpoint and radius have magnitude at most $1.34D+1$. A retained slope has magnitude at most $5U+1$. The box restriction on the offset has magnitude below $10D$. Before division the offset numerators have magnitude below $200UD^2+2D<2^{63}$. Unused small pivots have the harmless denominator one; their speculative slope is reset before it is multiplied by coordinate bounds. Intersections cap proposals before signed 32-bit storage.
* In `strip`, $S=2^{21}$, each incoming coefficient has magnitude at most $S$, and $c\le2S$. The midpoint sum and width are bounded by $2.7D$. In both sweep formulas $|A|,|B|,|C|<210DS$, and after the preliminary division even $(\lfloor210DS/1024\rfloor+3)S<2^{63}$. Solving the scalar strip uses at most $3SD$ in its numerators. Feasibility is checked as the resulting endpoints are restricted to $[-D,D]$. The final peak-coordinate intersection fits signed 32-bit storage.
* The individual words, final cyclic words and keys have fewer than 63 bits. Cyclic rotation masks off the high discarded bits **before** shifting. The join bounds its largest cumulative count by the product of its two list sizes and checks that product fits signed 64-bit arithmetic. The summary counters are Python integers.

For cyclic elimination and derivative products, the assumed machine arithmetic is IEEE 754 binary64, round to nearest, with gradual underflow. Basic interval operations round each lower result toward $-\infty$ with `nextafter`, each upper result toward $+\infty$. Multiplication takes all four rounded endpoint products and widens their minimum and maximum; monotonicity of rounding makes this equivalent as an enclosure to widening all four separately. Division encloses the reciprocal of an interval of fixed nonzero sign and then multiplies. Negation and reordering endpoints are exact. Matrix entries use separate elementwise operations, without a fused multiply-add or a BLAS reduction.

For coarse linearization the integer residual numerators, including the quadratic remainder, have magnitude below $600D^2<2^{63}$. On the fine grid they are computed with arbitrary-precision Python integers. The conversion of each residual endpoint to binary64 is widened; division by $K^2$, a power of two, is an exact exponent shift at these magnitudes. Likewise $28c_i/K$, $c_i/2$, and the derivative entries $-28x_i$ at dyadic endpoints are exact because their integer significands fit within 53 bits, also on the fine grid. The computed deviation interval is scaled and added to the midpoint with outward bounds, clipped to $[-2G,2G]$, then rounded to the enclosing grid endpoints. The clipping interval strictly contains the search region. The integer threshold $10^p+3^p$ is converted to binary64 and widened upwards.

Overflow, invalid floating operations and division by zero raise exceptions. Finite trace endpoints are checked before acceptance and finite elimination endpoints before conversion to integers. Gradual underflow followed by outward widening encloses the real result, including rounded zeros. Every logical exit either discards a proved contradiction, accepts a separated trace, or passes its entire surviving box to another check. Finite depth and precision limits produce an explicit failure if the remaining box cannot be resolved. The claim is printed only after the period loop and terminal accounting checks succeed.

## Independent audits

The following are checks actually run in addition to the certificate. Scripts and stdout are in the separate `audit` directory of the working package.

* A scalar binary64 interval solver enumerated **all** binary necklaces, with pruning disabled in its enumerator, through period 14. It uses its own three-form scalar contraction, direct chronological matrix product and recursive subdivision. It excluded a sink in every case. At period 14 it visited 1,182 necklaces and proved the trace bound on 51 terminal pieces. Lack of an emptiness proof is not an existence test.
* Starting from separate scalar interval candidates, a numerical Newton solve of the full cyclic equations found the following numbers of distinct least-period cycles in $Q$, in order from 1 to 14. The counts were **1, 1, 0, 1, 0, 2, 4, 7, 6, 10, 14, 19, 32, 44**. In $X$ it also found the negative fixed point. Direct multiplication in the original coordinates gave minimum absolute trace approximately 13.2595 among the 32 period-13 cycles. For each retained solution the audit checked its numerical trace against an exact rational matrix-product enclosure on a box of radius $2^{-30}$ about the approximation. Counts based on Newton convergence and numerical deduplication serve only as a cross-check.
* A separate exact trajectory generator started with rational pairs and transported rational tangent vectors under the original unscaled recurrence. It identified finite marked segments by checking their amplitudes directly. For 973 realized marked boxes in six different peak positions, both the affine and tangent contractors retained the realized rational coordinates. This test uses finite trajectories and needs no periodic sink as a reference example.
* An exact dense rational Gaussian solve, with row exchanges and no cyclic reduction, checked the returned enclosures on 66 interval linear systems of odd and even sizes from 3 through 56. A direct short-word audit compared the two-window join to all $2^p$ binary words at $p=7,8,9,10$; each appeared exactly once. A separate string-based join also reproduced the result on planted 48-, 54-, 59- and 62-bit words. A nested-loop comparison checked 11,568 further pairs with repeated join keys. Products of zero-slope matrices, all strictly attracting, stayed undecided by the nonsink trace test for lengths 1 through 59.

### Supervisor audits (independent code, written and run separately from the certificate's author)

* **Brute force, no marked-phase lemma, periods 1 to 25.** A separate scalar Python program (outward rounding with `math.nextafter` after every operation) enumerates *all* binary necklaces of length $p$ with no pruning table, contracts the cyclic box with the three solved forms of the recurrence, bisects, and requires on every surviving piece a chronological interval matrix product with $|\operatorname{tr}DH^p|\ge1+b^p$. It certified every period $p\le25$ (1,342,184 necklaces and 4,579 terminal pieces at $p=25$). This confirms the theorem on that range by a route that shares no code and no key lemma with `run.py`.
* **Planted-orbit test of every pruning table.** The danger in a marked-phase search is an unsound deletion: the tables are tiny (308 central words), so a wrongly deleted word would make the certificate vacuous. An oracle independent of `run.py` generates genuine floating-point orbit segments on times $-28,\dots,35$ and decides, from the exact one-parameter family $t_i=\alpha_i+\beta_i t_{-1}$, whether a tangent with $t_0=1$ and all $|t_i|\le1-10^{-7}$ exists on a window. Every such segment *must* be covered by a table box (sign word present and all coordinates inside one of its boxes). Two samplers were used (random perturbation with rescaling, and a line-zoom search for near-tangencies). Results: central table $[-11,13]$: 73,000 segments, 203 distinct words; right arm at $+4,+8,+12,+16,+22$ steps: 2.36 million segments (211 distinct words on $[-11,35]$, the same 211 from both samplers); left arm at $+4,+8,+12,+17$ steps: 3.46 million segments (up to 23,508 distinct words on $[-28,13]$). **No segment was missing from its table and none lay outside its box.**
* **Cyclic-stage primitives on genuine periodic orbits.** For 691 numerically computed cyclic solutions of periods 3 to 16 (Newton-polished, including repetitions of shorter cycles) and boxes of four sizes around each (2 to 60,000 grid units, 2,764 boxes), the cyclic sweeps and the linearised elimination `newton` never removed the true orbit, and the interval returned by `product` always contained the trace computed with 40-digit arithmetic.
* **Reading.** `run.py` was read line by line against this README: the three solved forms and their floor/ceiling directions, the square-root table, both strip sweeps (including the factors $1.2$, $0.6$, $0.3$ at and around the marked time), the rescaling paddings, the affine restriction, the index maps of the cyclic reduction and its back-substitution, the join keys and the serialised pair enumeration, the folding for $p<47$, and the terminal accounting.

### Choice of the cutoff

The same program with `LIMIT = 58` also terminates successfully (260 s on the same machine, identical counts through period 56), and a variant reached 59 in 518 s. The released cutoff is 56 so that the certificate keeps a factor of about four against the ten-minute limit on slower hardware; the cost grows by a factor of about 1.6 per period.

## Prior work and limitations

Galias (2001) reports enumeration through period 30 in the trapping region. Galias and Tucker (2014) discuss the periodic-sink conjecture, and Galias and Tucker (2015) describe the rigorous period-28 result. The problem brief also records an unrefereed period-31 claim. Reported exclusions in other open pull requests on this problem (claim values only) reach 32, 35 and 39. The present certificate uses none of those bounds as an input. The historical comparison follows the supplied offline problem materials.

The theorem leaves open both the existence of a sink of larger period and the possibility that there is no sink at all.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
