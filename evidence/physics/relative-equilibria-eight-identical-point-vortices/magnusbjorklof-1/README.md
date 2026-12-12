# Finiteness for eight identical planar vortices

The enclosure is **19 ≤ V₈ ≤ 5,255 equivalence classes**. The lower bound isolates the 19 numerically reported shapes. The upper bound follows by excluding a complex algebraic curve of normalized equilibria and applying a multihomogeneous Bézout bound. The gap leaves the completeness of the 19-shape catalogue open. The program checks the limiting systems by rational real-root isolation and explicit inequalities. It also checks the 19 physical roots independently.

## 1. Complex curves and their limiting partitions

Center the positions and normalize the angular multiplier to 1. Complexify the conjugate coordinate to an independent variable w. On the collision-free set the equations are

    w_i = Σ_{j≠i} 1/(z_i−z_j),      z_i = Σ_{j≠i} 1/(w_i−w_j).

Both coordinate sums vanish. The gauge (z,w) ↦ (tz,w/t) preserves the equations. Slicing by z₂−z₁ = 1 gives one point per gauge orbit. The physical solutions embed in this slice after applying the gauge to (z,conjugate(z)). Pairing opposite forces gives z·w = 28, where the dot product is bilinear.

If the slice were infinite, its quasi-affine algebraic set would contain an algebraic curve. On the smooth projective model of such a curve some sᵢⱼ = (zᵢ−zⱼ)(wᵢ−wⱼ) must have a pole. Indeed, if all sᵢⱼ were constant, write uᵢ=zᵢ−z₁, vᵢ=wᵢ−w₁ and b=s₁₂≠0. Then uᵢvᵢ=s₁ᵢ and (1−uᵢ)(b−vᵢ)=s₂ᵢ give a nonzero constant-coefficient quadratic for each uᵢ. All differences and hence the centered coordinates would be constant. A nonconstant meromorphic function on a compact curve has a pole. This reduction also appears in recent work on generic circulations. The rest of the exclusion uses equality of all eight circulations. [Generic finiteness, §3](https://arxiv.org/html/2611.19478v1)

Let τ be a local parameter at that pole. For any real t avoiding the finitely many orders of z differences and negatives of orders of w differences, put R=|τ|^t. Group indices into a partition P by zᵢ−zⱼ=o(R) and a partition Q by wᵢ−wⱼ=o(1/R). Differences outside a block are larger than the corresponding scale by a factor tending to infinity. Write P and Q also for the real orthogonal projections that average entries on each block. Orthogonality of these real constant subspaces extends to the bilinear pairing over the complex numbers.

Here are two consequences of the force equations at every such cut.

1. **Each partition has small opposite block means.** We have z−Pz=o(R) and w−Qw=o(1/R). Internal forces cancel on taking block means. The external denominators are large, so Pw=o(1/R) and Qz=o(R). In particular Q(Pz)=o(R). In the block-constant space im(P), decompose Pz into a vector in im(P)∩ker(Q) and a complementary vector of size o(R). This follows by inverting the fixed linear map Q on a complement of its kernel. Likewise Qw splits into a vector in im(Q)∩ker(P) and a complementary vector of size o(1/R). The first summand in each decomposition annihilates the entire opposite block-constant space. Hence (Pz)·(Qw)=o(1).
2. **The two numbers of internal pairs add to 28.** Expand (z−Pz)·w by substituting the forces. Each unordered pair internal to P contributes exactly 1 by cancellation. External summands tend to zero because their numerator is o(R). Interchanging z and w gives the internal Q count from z·(w−Qw). Their sum differs from z·w by (z−Pz)·(w−Qw)−(Pz)·(Qw), which tends to zero by the preceding estimates. Thus
   Σ_{B∈P} binom(|B|,2) + Σ_{C∈Q} binom(|C|,2) = 28.

The checker enumerates the integer partitions of 8. Besides the full/singleton pair, the possible sizes from the pair-count identity, up to exchange, are

| P block sizes | Q block sizes |
| --- | --- |
| 1, 1, 2, 4 | 1, 7 |
| 1, 1, 6 | 3, 5 |
| 2, 3, 3 | 1, 7 |
| 2, 6 | 4, 4 |

In each case Q has two blocks. Their w means differ by more than the cut scale. Since Pw=o(1/R) and w−Qw=o(1/R), the matrix of intersection counts M with entries |B∩C| must have a nontrivial kernel. Otherwise a constant left inverse would make both Q block values o(1/R), contradicting their separation. Thus its two columns are proportional. Each row B must meet the first column in exactly |B||C₁|/8 indices. Integrality leaves only P=(2,6), Q=(4,4), with intersection rows (1,1) and (3,3), up to exchange.

As t increases, P refines and Q coarsens. At the two extremes the partitions are respectively full/singleton and singleton/full. If there were only these two states, all z differences would have one order and all w differences its negative, giving no pole of any sᵢⱼ. There is therefore an intermediate state. All allowed intermediate partitions have two blocks on each side. Refinement with the same block count keeps the partition fixed. Consequently there are exactly two cut values where the state changes. Exchanging z and w if needed, we may use the displayed rows and columns. All within-row z differences have the finer order and all between-row differences the coarser one. The w orders are the negatives in reverse order.

## 2. Excluding the remaining degeneration

Use the gauge to set the difference of the two row means in z equal to 1, the small row first. Their means aᵢ are now 3/4 and −1/4. Define h as the reciprocal of the difference of the two column means in w. Then h tends to zero. Write

    zᵢ = aᵢ + h xᵢ,        wᵢ = bᵢ/h + yᵢ,

where bᵢ is 1/2 or −1/2 according to the column. Each row sum of x is zero and each column sum of y is zero. The two-scale conclusion shows that x and y have finite limits. The limiting x values are distinct within each row and the limiting y values distinct within each column. This follows directly by taking orders after the gauge change: the within-row z gaps have the order of h, and the within-column w gaps have order zero.

The force equations are stationarity of S = Σ zᵢwᵢ − Σᵢ<ⱼ log(zᵢ−zⱼ) − Σᵢ<ⱼ log(wᵢ−wⱼ). Local logarithm branches suffice since only derivatives occur. The 1/h term vanishes by a·b=0. The log(h) terms cancel because there are 16 within-row pairs in z and 16 between-column pairs in w. The remaining expression is analytic in (h,x,y) near any admissible limit. Its value at h=0, up to a constant, is

    S₀ = b·x + a·y − Σ_same row log(xᵢ−xⱼ) − Σ_same column log(yᵢ−yⱼ).

The coefficient of h is x·y. In fact the sums of all first-order terms from the between-row and between-column logarithms vanish identically on the centered inner variables. The second derivative in h at fixed (x,y) is

    C = Σ_different rows (xᵢ−xⱼ)² + Σ_different columns (yᵢ−yⱼ)²,

with each unordered pair counted once. Both outer gaps have unit magnitude.

At a critical point of S₀ each inner group solves Σ_{j≠i}1/(uᵢ−uⱼ)=gᵢ with zero mean u, and g given by b in a row or a in a column. The constrained gradient gives the same equations since the loads have zero sum in that group. All limiting positions are real: the imaginary parts of the force equations are a complete-graph Laplacian with positive edge weights 1/|uᵢ−uⱼ|² applied to Im(u), so all imaginary parts equal the zero mean.

In an increasing order of distinct real positions, every strict prefix of the loads has negative sum by cancellation of its internal forces. On the centered chamber the Hessian H of the real potential, using log absolute differences, is the positive definite complete-graph Laplacian with weights 1/(uᵢ−uⱼ)². Thus there is at most one critical point for each load order. In the two-element row the positions are exactly +1 and −1 according to the sign of b. In the six-element row only two distinct load orders survive the prefix test. In each four-element column the three negative loads precede the positive load. The checker enumerates these orders and isolates their roots in Euclidean balls of radius 10⁻⁶ in the normalized inner coordinates. At each rational center c, with D bounding the diameter throughout the ball, it verifies ||∇S₀(c)||₂ < (n/D²)·10⁻⁶. The centered Hessian has smallest eigenvalue at least n/D² throughout. The gradient therefore points outward on the sphere and the minimum on the ball lies inside. Strict convexity gives uniqueness on the entire chamber.

The implicit function theorem now makes the stationary inner variables analytic functions of h near each limit, since their centered Hessian H is invertible. Let S*(h) denote S with these variables substituted. A curve of full stationary solutions would have (S*)′(h)=0 along infinitely many h tending to zero, forcing (S*)″(0)=0. Implicit differentiation gives

    (S*)″(0) = C − gᵀ H⁻¹ g,

where H is the direct sum of the four centered inner Laplacians and g is the gradient of x·y on the centered variables. In a row g is the centered part of y and in a column the centered part of x.

There are 2·3!·3! = 72 assignments to check after fixing the labels of the three x positions in each column of the large row. For each, the checker proves (S*)″(0) < −100 in the chosen coordinates. It takes the sum of (|cᵢ−cⱼ|+2·10⁻⁶)² as an upper bound on C. For each group it proposes a rational centered test vector v and bounds gᵀH⁻¹g from below by 2g·v − vᵀHv. The dot products use outward bounds from the root balls and each edge weight is bounded above by 1/(|cᵢ−cⱼ|−2·10⁻⁶)². Floating arithmetic only proposes the test vector. Every inequality is checked with exact fractions. This contradicts stationarity for every possible limiting branch, hence the complex collision-free slice is finite.

## 3. Counting with algebraic degrees and rotational symmetry

Write pⱼ=Σᵢ zᵢʲ. Multiplying the w force equations by zᵢᵏ, summing and pairing terms gives

    Σᵢ zᵢᵏ wᵢ = (Σ_{j=0}^{k−1} pⱼ pₖ₋₁₋ⱼ − k pₖ₋₁)/2.

Use these moment equations and their z,w interchanges for k=0,…,7. They are equivalent to the forces wherever both coordinate lists are distinct, by the invertible Vandermonde matrices. The two k=0 equations give the centers and the two k=1 equations coincide. After eliminating the centers and setting z₂−z₁=1 there are six free z variables and seven free w variables. The remaining 13 equations have bidegrees bounded by (1,1), (k,1) and (1,k) for k=2,…,7. The multihomogeneous Bézout bound for isolated points in the product of projective spaces is the coefficient of A⁶B⁷ in

    (A+B) ∏_{k=2}^7 (kA+B)(A+kB).

This gives 209,194,539 labeled complex points as an upper bound. Components supported on the collision locus or at infinity do not affect the upper bound for isolated collision-free points, by the isolated-point form of Bézout or by generic perturbation of the homogenized equations.

For a prescribed pairing under the half-turn, take the four representatives and their negatives. Set the first representative's z coordinate to 1 by the gauge. There are three free z and four free w variables. The even moments vanish identically by parity. The odd moments k=1,3,5,7 and their interchanges again imply the full forces by Vandermonde. This subsystem is finite since it embeds, after normalization, into the full finite slice. The coefficient of A³B⁴ for the product with k=3,5,7 gives at most 24,827 signed and labeled paired solutions.

A rotation fixing a configuration fixes its centroid. With at most one vortex there, the order d of its rotation group divides either 8 or 7. The orders above 2 account for exactly four shapes. The order-7 shape is a regular heptagon plus its center. Order divisible by 4 gives two concentric squares. For completeness write their radii r≤R and let ε be the relative phase of their fourth powers. At a vertex of the smaller square, multiplying its force by z gives r² = 3/2 + 4A/(A−B), where A and B are the fourth powers of representatives. This must be real, so ε=+1 or −1, and r²+R²=7 by normalization. For t=r²/R² in (0,1] the equation becomes εt²(3t−11)=11t−3. For ε=+1 the polynomial factors as (t+1)(3t²−14t+3). For ε=−1 it factors, up to sign, as (t−1)(3t²−8t+3). Each quadratic has exactly one positive root below 1. The root t=1 is the regular octagon. Conversely these equations give the forces at both radii by symmetry and the virial identity. The two unequal-radius shapes have rotation order 4. The regular heptagon with center and the regular octagon satisfy the force equations directly.

A physical shape of rotation order d gives at least 8!/d points of the full labeled gauge slice. A half-turn shape gives at least 2⁴4!/d points of the paired slice. Reflection is already allowed when counting the physical classes. Applying the paired bound after accounting for the two order-4 shapes and the octagon leaves at most 128 classes of exact rotation order 2. Applying the full bound with those 128 classes, the four high-order shapes and the remaining order-1 shapes gives V₈ ≤ 5,255.

## 4. Isolating 19 real configurations

For the lower bound fix the eighth y coordinate at zero, delete the corresponding equation, and write F for the remaining 15 force residuals in physical coordinates with multiplier 1. In every candidate box the eighth x coordinate is strictly positive. The identity Σᵢ pᵢ × Fᵢ=0 for central forces then recovers the omitted scalar equation. Summing all forces recovers zero centroid.

For each embedded center c take coordinate radius r=10⁻⁹ normalized length units and a rational approximate inverse M of DF(c). The checker verifies q=||I−M DF(c)||∞ + 10000r ||M||∞ < 1 and ||M F(c)||∞ + qr < r. For each pair displacement u the derivative of u/|u|² is I/|u|²−2uuᵀ/|u|⁴. Each entry varies along a direction v by at most 14|v|/|u|³. The center separation exceeds 3/4 normalized length units, and displacement changes by at most 2√2r < 3r, leaving separation above 1/2. Each block entry therefore changes by at most 336r. The row-sum bound for the full Jacobian is at most 28·336r < 10000r. The verified contraction x ↦ x−MF(x) has a unique fixed point in the box, and the first inequality ensures M is invertible.

The minimum squared pair distance in each box lies within 65r normalized squared length units of the center value, since the center coordinates have magnitude below 4. The 19 exact intervals are pairwise disjoint. This quantity is invariant under the remaining equivalences after fixing the multiplier. It separates the 19 physical classes. [Numerical catalogue of Dirksen and Aref](https://backend.orbit.dtu.dk/ws/files/6247997/46B8Ed01.pdf)

Run `python3 run.py` with NumPy. The official single-core Docker check completed in 1 second on the submission machine. The script embeds all center data, verifies the finite lists and prints the class-count interval as two exact integer strings.
