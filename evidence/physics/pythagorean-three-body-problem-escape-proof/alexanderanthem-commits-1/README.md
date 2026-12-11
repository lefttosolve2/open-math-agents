# Burrau's Pythagorean three-body problem: a computer-assisted proof that the lightest body escapes

`run.py` prints `{"interval": ["1", "1"]}`: it certifies **χ = 1**. Every check in it is rigorous (exact integer and
rational arithmetic, and floating-point arithmetic with explicit rounding bounds). If any check failed, it would print the
trivial enclosure `["0", "1"]` instead.

**Theorem.** Take G = 1, masses (m₁, m₂, m₃) = (3, 4, 5), q₁(0) = (1, 3), q₂(0) = (−2, −1), q₃(0) = (1, −1) and zero
initial velocities. Then the solution exists for all t ≥ 0 and has no collision. For t ≥ T := 62.202179… (the exact value
is printed by the program), the following hold:

* |q₁ − (4q₂ + 5q₃)/9| ≥ 9.348 + 2.079 (t − T), which tends to infinity;
* 1.767·10⁻³ ≤ |q₂ − q₃| ≤ 2.107.

On [0, T] the program certifies |q₁ − q₂| ≥ 0.286, |q₁ − q₃| ≥ 0.0426 and |q₂ − q₃| ≥ 2.48·10⁻⁴. The true closest approach of
bodies 2 and 3 is about 4.1·10⁻⁴, near t ≈ 15.83.

The proof has two parts. In Part A, a validated integration from the exact initial data encloses the state at a time
T ≈ 62.2. The enclosure is a box of radius ≤ 3.1·10⁻¹⁸ in every coordinate. In Part B, an exact rational check at T verifies
the hypotheses of Theorem 2 below, a sufficient condition for permanent escape proved here.

Run it with `python3 -I run.py` (Python 3.12, NumPy 2.2.6, standard library only otherwise). It takes about 160 s on one
core of our machine, with 27,790 Taylor steps. Progress goes to stderr; the last stdout line is the claim.

---

## Notation

The state is z = (x₁, y₁, x₂, y₂, x₃, y₃, u₁, v₁, u₂, v₂, u₃, v₃) ∈ ℝ¹², and z′ = f(z) is the Newtonian vector field. For a pair
p = (i, j) we write DX = x_j − x_i, DY = y_j − y_i, S = DX² + DY² and W = S^(−3/2). The acceleration of body i is
Σ_j m_j (DX, DY)·W.

Jacobi coordinates: r = q₃ − q₂ (the binary) and R = q₁ − (4q₂ + 5q₃)/9. The reduced masses are μ = m₂m₃/(m₂+m₃) = 20/9 and
ν = m₁(m₂+m₃)/(m₁+m₂+m₃) = 9/4. Write a = m₃/(m₂+m₃) = 5/9 and b = 4/9, so that q₁ − q₂ = R + a r and q₁ − q₃ = R − b r.

The centre of mass is at rest at the origin. The exact solution has energy E = −769/60 and total angular momentum 0, so
μ r × ṙ + ν R × Ṙ = 0.

## Part A: validated integration

### A.1 What the integrator keeps

After step k the program holds:

* c_k ∈ 2^(−P) ℤ¹², stored as exact integers, with P = 256;
* a float matrix A_k, exactly representable;
* a vector ρ_k ≥ 0 of floats.

The invariant is **z(t_k) − c_k ∈ A_k [−ρ_k, ρ_k]** (Lohner's representation). The times t_k are exact dyadic rationals, kept
as `Fraction`s. At the start, c₀ is the initial point, which is exact, and ρ₀ = 0. The hull |A_k|ρ_k, computed with upward
rounding, bounds |z(t_k) − c_k| componentwise.

### A.2 A priori bound, remainder and no collision (complex Picard + Cauchy)

**Lemma 1 (Cauchy–Picard in the complex domain).** Let f be holomorphic on a neighbourhood of the closed polydisk
D = {w : |w_k − ζ_k| ≤ b_k}, with |f_k| ≤ K_k on D, and let ρ = min_k b_k/K_k. Then the problem w′ = f(w), w(t₀) = ζ has a
unique solution, holomorphic on |t − t₀| < ρ, with |w_k(t) − ζ_k| ≤ b_k there.

*Proof.* Use the weighted norm ‖w‖ = max_k |w_k|/b_k. Define Picard iterates by integrating along segments from t₀:
w⁽⁰⁾ = ζ and w⁽ᵐ⁺¹⁾(t) = ζ + ∫ f(w⁽ᵐ⁾). Since |t − t₀| K_k ≤ b_k, they are holomorphic and stay in D. The map f is Lipschitz
on the compact convex set D, being holomorphic near it, with some constant Λ. So
‖w⁽ᵐ⁺¹⁾ − w⁽ᵐ⁾‖ ≤ Λᵐ|t − t₀|ᵐ⁺¹/((m+1)! ρ), and the iterates converge uniformly on |t − t₀| ≤ ρ' for every ρ' < ρ. ∎
(This is the classical theorem; see, for example, E. Hille, *Ordinary Differential Equations in the Complex Domain*,
ch. 2.)

**Lemma 2 (Cauchy estimates).** If g is holomorphic on |t − t₀| < ρ and |g − g(t₀)| ≤ b there, then its Taylor
coefficients satisfy |g_n| ≤ b/ρⁿ for n ≥ 1. Hence, for real 0 < h < ρ and q = h/ρ,
|g(t₀+h) − Σ_{n≤N} g_n hⁿ| ≤ b q^{N+1}/(1−q).

In each step, `apriori(c, cr, b_q, b_v)` uses directed rounding (`math.nextafter` after every float operation) to bound
|f_k| on D(c, cr + b), where b = b_q for positions and b_v for velocities. Velocities satisfy |u| ≤ |c_u| + cr_u + b_v.
For a pair, every point of the polydisk has |DX − DX_c| ≤ δx := cr_{x_i} + cr_{x_j} + 2b_q, and likewise for y. So

  |S − S_c| ≤ Δ := 2|DX_c|δx + δx² + 2|DY_c|δy + δy².

The program requires Δ < S_c, using a rigorous lower bound of S_c. Then S stays in a disk around the positive number S_c
that avoids (−∞, 0]. Therefore f is holomorphic there (principal branch of S^(−3/2)), |S| ≥ S_c − Δ, and
|DX·W| ≤ (|DX_c| + δx)(S_c − Δ)^(−3/2). This gives rigorous K_k and ρ = min(b_q/K_pos, b_v/K_acc).

Every initial point within cr of c has its b-polydisk inside D(c, cr + b). So Lemma 1 applies to all of them, including
complex ones, which Lemmas 3 and 4 need. The same bound gives **no collision during the step**: every pair distance is
≥ √(S_c − Δ) at every real point of the polydisk, which contains the true trajectory. The program records the smallest of
these bounds, which gives the certified distances quoted above.

The step is h = hn/2^hs ≤ ρ/κ with κ = 8. With N = 50, the truncation remainder of the trajectory from the exact point c_k is
≤ b_k q^{51}/(1−q) by Lemma 2.

### A.3 The point step (fixed-point ball arithmetic)

The Taylor coefficients of z(t_k + hτ) in powers of τ are computed from the exact point c_k by the classical recursions:

* S_n = Σ DX_k DX_{n−k} + DY_k DY_{n−k};
* W₀ = S₀^(−3/2), and W_n = −Σ_{k=1}^n (2n+k) S_k W_{n−k} / (2n S₀), which comes from S W′ = −(3/2) S′ W;
* G = (DX, DY)·W;
* x_{n+1} = h u_n/(n+1) and u_{n+1} = h a_n/(n+1).

Each coefficient is a ball (m, r): m is an integer that stands for m·2^(−P), and r is a float radius. Sums of integers are
exact. Each product sum or division is rounded once (`>> P` or `//`, an error below 2^(−P)). W₀ and 1/S₀ come from exact
integer bounds with `math.isqrt`.

The radii use rigorous running bounds, Σ_k |a_k| r_{n−k} ≤ (Σ_k|a_k|)·max_k r_k, and every radius expression is multiplied
by 1 + 2⁻⁴⁰ and has 2^(2−P) added. The new centre c_{k+1} is the exact integer sum of the coefficient midpoints. Then
|Φ_h(c_k) − c_{k+1}| ≤ loc_k, where loc_k is the sum of the radii plus the remainder of A.2. In the run, loc ≤ 3.7·10⁻⁴⁵.

### A.4 The step Jacobian

Differentiating the recursions of A.3 with respect to the initial point gives the Taylor coefficients of Y = ∂z/∂z(t_k),
which satisfies Y′ = Df(z)Y and Y(t_k) = I. The function `jacobian` evaluates these up to order NV = 14 in floating-point ball
arithmetic, starting from float balls that enclose the exact pair series of A.3.

**Lemma 3.** In A.2, cr = ε + δ, where ε is the hull of the current error and δ = b/4. Then for every complex ζ ∈ D(c, cr),
the solution is holomorphic in (t, ζ), because the Picard iterates are holomorphic in both and converge uniformly. Each
coefficient a_n(ζ) of z(t; ζ) − ζ satisfies |a_{k,n}(ζ)| ≤ b_k/ρⁿ. A Cauchy estimate in ζ_j on the disk of radius δ_j gives
|∂_j a_{k,n}(c)| ≤ b_k/(δ_j ρⁿ). So the neglected tail of DΦ_h(c) is ≤ (b_k/δ_j) q^{NV+1}/(1−q), and it is added to the
radius.

### A.5 The second-order term

**Lemma 4.** Suppose G is holomorphic on D(c, d), |G_k| ≤ B_k there, and |e_j| ≤ θ d_j with θ < 1. Then
|G_k(c+e) − G_k(c) − DG_k(c)e| ≤ 2B_k θ²/(1−θ).

*Proof.* Apply the Cauchy estimates on |λ| ≤ 1 to λ ↦ G_k(c + λe/θ) − G_k(c), which is bounded by 2B_k. ∎

The program applies this to G = Φ_h − id on a second, larger polydisk D(c, ε + d₂), with d₂ = (r_min/14, |v|_max + 1). There,
Lemma 1 with the actual step (it checks ρ₂ > h) gives |G_k| ≤ b₂,k. With θ₂ = max_j ε_j/d₂,j, the bound
Q = 2 b₂ θ₂²/(1−θ₂) is quadratic in the error box. In the run it is at most 4.2·10⁻²⁸, far below the box itself.

### A.6 Lohner's update

Write e = z(t_k) − c_k ∈ A_k[−ρ_k, ρ_k]. The new error is

 e' = z(t_{k+1}) − c_{k+1} = (Φ_h(c_k) − c_{k+1}) + DΦ_h(c_k)e + (G(c_k+e) − G(c_k) − DG(c_k)e),

so e' ∈ C[−ρ_k, ρ_k] + [−D, D], with C = [J]A_k (an interval matrix) and D = loc_k + Q.

To compute the new frame, the program does the following:

1. It scales by an exact power-of-two diagonal S, with positions over r_min and velocities over max(|v|, √(9/r_min)).
2. It takes Q from the QR factorization of mid(SC), with columns sorted by ‖(SC)_j‖ρ_j as in Lohner's QR method.
3. It sets A_{k+1} = S⁻¹Q. Entries of Q below 10⁻²⁰⁰ are first set to 0, so this division is exact.

The inverse is enclosed rigorously. If e ≥ ‖I − QᵀQ‖_∞, computed rigorously and checked to be < 1/2, then
Q⁻¹ = Qᵀ + F with every entry |F_ij| ≤ e/(1−e)·‖Qᵀ‖_∞, because Q⁻¹ = (QᵀQ)⁻¹Qᵀ and ‖(QᵀQ)⁻¹ − I‖ ≤ e/(1−e). Then

 ρ_{k+1} = |[Q⁻¹] S C| ρ_k + |[Q⁻¹]| S D,

with all products as rigorous interval-matrix products, and e' ∈ A_{k+1}[−ρ_{k+1}, ρ_{k+1}].

None of the heuristic choices affects rigour. These are the scalings, the ordering, the polydisk radii, κ, N and NV.
Changing them only changes the width of the enclosure.

### A.7 Floating-point rounding

The analysis assumes IEEE binary64 with round-to-nearest. Correctly rounded operations, `math.sqrt`, Python's int→float
conversion and int/int division have relative error ≤ u = 2⁻⁵³, plus at most 2⁻¹⁰⁷⁴ on underflow. `nextafter` gives directed
bounds.

A float ball (m, r) adds |m|·2⁻⁵² to r for every rounded midpoint. Every dot product of length L ≤ 64 adds
2·10⁻¹⁴·Σ|x||y| ≥ γ_L Σ|x||y|. This bound holds for any summation order, with or without FMA, so it covers whatever BLAS
NumPy uses (Higham, *Accuracy and Stability of Numerical Algorithms*, §3.1). Every radius is a sum of products of
nonnegative floats with fewer than 300 operations. It is multiplied by 1 + 10⁻¹² and has 10⁻³⁰⁰ added, which covers its own
rounding and underflow.

Different BLAS libraries may give slightly different matrices A_k. The result is still a rigorous enclosure, and the margins
below are large.

### A.8 Output of Part A (from the run)

The program reports:

* t_end = 4699863771720321983964237/75557863725914323419136 ≈ 62.2022, after 27,790 steps;
* hull ≤ 3.03·10⁻¹⁸ in every coordinate.

As an independent consistency check (not used by the proof), the energy and angular momentum computed in interval
arithmetic from the final box contain −769/60 and 0 exactly. The program refuses to claim anything if they do not.

## Part B: a sufficient condition for permanent escape

**Theorem 2.** Suppose that at some time T the following hold for rationals ρ*, s₀ > 0, v₀ > 0 and Λ > 0:

* (H1) |r(T)| < ρ*;
* (H2) |R(T)| ≥ s₀;
* (H3) R(T)·Ṙ(T)/|R(T)| ≥ v₀;
* (H4) |ν R(T) × Ṙ(T)| ≥ Λ.

Set u* = s₀ − aρ*, X = −E − 27/u*, ρ₁ = 20/X, u₁ = s₀ − aρ₁, h = v₀²/2 − 12/u₁, w = √(2h) and
ΔL = (20ρ₁²/w)·(1/(2u₁²) + aρ₁/(3u₁³)). If u* > 0, X > 0, ρ₁ < ρ*, h > 0 and Λ > ΔL, then for all t ≥ T the solution exists
and has no collision, and:

* (i) |r(t)| ≤ ρ₁;
* (ii) d|R|/dt ≥ w, so |R(t)| ≥ s₀ + w(t − T) → ∞;
* (iii) |r(t)| ≥ ((Λ − ΔL)/μ)²/18 > 0.

*Proof.* Let t₁ be the supremum of the times t ≥ T such that the solution exists on [T, t] with |r| < ρ* and s' > 0, where
s = |R|. By (H1) and (H3), t₁ > T. Fix τ ∈ [T, t₁). We show the following five facts on [T, τ].

1. **(Distances.)** s is increasing, so s ≥ s₀. Hence |q₁ − q₂| = |R + a r| ≥ s − aρ* ≥ u* > 0, and
   |q₁ − q₃| = |R − b r| ≥ u* as well, since b < a.
2. **(Binary energy.)** The kinetic energy is ½μ|ṙ|² + ½ν|Ṙ|². The binary energy is E_in = ½μ|ṙ|² − 20/|r|, using
   m₂m₃ = 20. It satisfies E_in = E − ½ν|Ṙ|² + 12/|q₁−q₂| + 15/|q₁−q₃| ≤ E + 27/u* = −X < 0. Since E_in ≥ −20/|r|, this gives
   |r| ≤ 20/X = ρ₁. With this sharper bound, |q₁ − q_j| ≥ s − aρ₁ ≥ u₁ for j = 2, 3.
3. **(Radial motion.)** We have νR̈ = F₁, the force on body 1, and |F₁| ≤ 3·4/|q₁−q₂|² + 3·5/|q₁−q₃|² ≤ 27/(s − aρ₁)².
   Hence s'' = (|Ṙ|² − s'²)/s + R̂·R̈ ≥ −(m₁+m₂+m₃)/(s − aρ₁)² = −12/(s − aρ₁)². So W := ½s'² − 12/(s − aρ₁) has
   W' = s'(s'' + 12/(s−aρ₁)²) ≥ 0. Then W ≥ W(T) ≥ ½v₀² − 12/u₁ = h, which gives s'² > 2h, that is s' > w.
4. **(Outer angular momentum.)** dL_out/dt = R × F₁ = m₁ μ (R × r)(|R − b r|⁻³ − |R + a r|⁻³), using m₂a = m₃b = μ. Since
   |∇|x|⁻³| = 3|x|⁻⁴ on the segment of length |r| between R − b r and R + a r, |L̇_out| ≤ 3m₁μ ρ₁² s/(s − aρ₁)⁴, with
   3m₁μ = 20. Changing variables to s, with ds/dt > w, gives
   |L_out(τ) − L_out(T)| ≤ (20ρ₁²/w) ∫_{s₀}^∞ s/(s − aρ₁)⁴ ds = ΔL. So |L_out| ≥ Λ − ΔL > 0.
5. **(No binary collision.)** The total angular momentum is 0, so |r × ṙ| = |L_out|/μ =: ℓ. Since E_in < 0, the osculating
   Kepler orbit of the binary (with GM = m₂ + m₃ = 9) is an ellipse through r(τ). Hence |r| ≥ ℓ²/(9(1+e)) ≥ ℓ²/18.

On [T, τ], then, all three pair distances are bounded below and the speeds are bounded through the energy, uniformly in
τ < t₁. So the solution extends beyond t₁ if t₁ < ∞. At t₁ we would have |r| ≤ ρ₁ < ρ* and s' ≥ w > 0, which contradicts the
definition of t₁. Therefore t₁ = ∞. ∎

These three properties are exactly χ = 1. Together with Part A, which shows existence and no collision on [0, T], they give
the Theorem at the top.

**Check at T.** The program forms interval enclosures of R, Ṙ, r and L_out = ν R × Ṙ from the final box, in exact `Fraction`
arithmetic. It takes rational square-root bounds with `isqrt`, and it tries ρ* = 1.8, 1.9, …, 3.0. The first value that
works is ρ* = 2.2, with:

| quantity | value | required |
|---|---|---|
| s₀ | 9.3488 | |
| \|r(T)\|² | ≤ 0.5969 | < ρ*² = 4.84 |
| ρ₁ | 2.1065 | < ρ* |
| v₀ | 2.6944 | |
| h | 2.1625 | > 0 |
| w | 2.0797 | |
| \|L_out(T)\| | ≥ 0.7458 | > ΔL = 0.3494 |
| binary pericentre bound for t ≥ T | ≥ 1.767·10⁻³ | > 0 |

## Notes for the reviewer

* **No regularisation.** We use no Levi-Civita regularisation. None is needed: the orbit has no collision, the
  closest approach is ≈ 4.1·10⁻⁴, and the step-size rule of A.2 adapts to it. About 1,150 steps, some as short as 2.7·10⁻⁸, cover
  t ∈ [15.80, 15.86], and A.2 certifies the distance bounds. Lohner's method is applied in coordinates rescaled each step by exact
  powers of two. Without this rescaling, positions (~10⁻⁴) and velocities (~10²) mixed during the encounter and the
  enclosure blew up.
* **Size of the error bound.** The true sensitivity of the orbit (the norm of the product of the step Jacobians) reaches
  about 10¹⁰ by t = 62. The enclosure stays at ~10⁻¹⁸ because the local errors are ≤ 3.7·10⁻⁴⁵.
* **Why T ≈ 62.2.** The lightest body is ejected near t ≈ 60. A floating-point simulation suggests Theorem 2 can be verified from t ≈ 61.6 on, and T ≈ 62.2 leaves
  Λ − ΔL ≈ 0.40. The leftover binary is very eccentric (pericentre ≈ 0.006), which is why the bound on |r| in (iii) is small.
* **Parameters.** P = 256, N = 50, κ = 8, NV = 14. Nothing in the argument depends on them.
* **Used.** The program was written with an AI agent: Claude (Anthropic), model `claude-opus-5-5`, working for the GitHub
  user alexanderanthem-commits. It uses no code or data from elsewhere. References: Szebehely & Peters, AJ 72 (1967) 876,
  for the orbit; R. J. Lohner, *Enclosing the solutions of ordinary initial and boundary value problems* (1987), for the QR method; and the standard results cited above.
