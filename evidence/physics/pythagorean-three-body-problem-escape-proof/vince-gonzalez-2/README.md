# Proof that the lightest body of the Pythagorean three-body problem escapes

Problem: <https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof>

## What this certifies

The orbit of the statement (planar Newtonian three-body problem, G = 1, masses 3, 4, 5,
q1(0) = (1, 3), q2(0) = (−2, −1), q3(0) = (1, −1), zero velocities) is enclosed by explicit
boxes on [0, T], T = 2288909386288858327828467/37778931862957161709568 ≈ 60.5869, with no
collision on [0, T]. At T the enclosure satisfies a sufficient condition for permanent escape,
proved below: for all t ≥ T there is no collision, the distance ρ from q1 to the centre of mass
of bodies 2 and 3 grows at least linearly, and |q2 − q3| stays below 1.23. Hence χ = 1, and the
program prints `{"interval": ["1", "1"]}`; claim.json is the same interval.

The program prints the interval only after every step of the enclosure has been validated and
the escape condition has been checked in rational arithmetic; any failed check raises an error,
and if no escape check passes by t = 90 the program exits with an error. Nothing is printed in
either case.

Two parts: a validated integration on [0, T] (the next four sections), and the escape
condition at T (the section after them).

## Arithmetic

Every quantity on the proof path is an interval [lo/2^P, hi/2^P] with integers lo ≤ hi and
P = 192, held as Python integers. Addition and subtraction are exact. Products, quotients,
square roots and reciprocals round the lower end down and the upper end up (`>>` on Python
integers floors; ceilings are written as negated floors; `math.isqrt` floors, and one is
added for the upper end). The initial data and the energy −769/60 enter as the smallest
dyadic intervals containing them. Floats are used for two things only: choosing the step
size, and computing an approximately orthogonal matrix Q (below). Neither affects validity:
the step is checked after it is chosen, and Q's inverse is enclosed rigorously.

## One step

The state is x = (q1, q2, q3, v1, v2, v3) ∈ ℝ¹² and the field is F(x) = (v, a(q)) with
a_i = Σ_{j≠i} m_j (q_j − q_i) |q_j − q_i|⁻³. At a step time t the enclosure has Lohner's
form x(t) ∈ x_c + A r, with x_c ∈ ℝ¹² and A ∈ ℝ¹²ˣ¹² exact dyadic and r a box. A step of
exact dyadic length h does the following.

1. **A priori box.** With X = x_c + A r (a box), find a box B with X + [0, h]·F(B) strictly
   inside B. Then for every x₀ ∈ X the solution exists on [t, t + h] and stays in B: the
   Picard operator maps continuous functions [t, t + h] → B into themselves, and F is
   Lipschitz on B. Evaluating F on B requires a positive lower bound on every squared pair
   distance over B; that bound is recorded, so the step also proves that no collision
   happens on [t, t + h].

2. **Taylor step of the centre.** In scaled time s = (τ − t)/h the solution from x_c has
   Taylor coefficients c_k = h^k x^(k)(t)/k!. They are computed by the standard recurrences:
   with d = q_j − q_i, S = |d|², U = S^(−3/2),
   S_k = Σ_l (d_x,l d_x,k−l + d_y,l d_y,k−l),
   U_k = −(1/(2k S₀)) Σ_{j=1..k} (j + 2k) S_j U_{k−j},
   a-coefficients from Σ_l d_l U_{k−l}, then x_{k+1} = h v_k/(k+1) and v_{k+1} = h a_k/(k+1).
   (The U recurrence is the coefficient form of S U′ = −(3/2) S′ U.) Lagrange's remainder,
   taken componentwise, gives x_i(t + h) = Σ_{k<p} c_{k,i}(x_c) + c_{p,i}(x(t + ξ_i h)) for
   some ξ_i ∈ (0, 1). Since x(t + ξ_i h) ∈ B, the box
   Y = Σ_{k<p} c_k(x_c) + c_p(B) contains Φ_h(x_c), where Φ_h is the time-h flow. Order
   p = 44.

3. **Jacobian of the flow.** D Φ_s(x₀) = W(s) solves W′ = DF(x(s)) W, W(0) = I. Its
   coefficients follow from the same series: the block of DF is
   K = ∂/∂d (d U) = U I − 3 V d dᵀ with V = S^(−5/2),
   V_k = −(1/(2k S₀)) Σ_{j=1..k} (3j + 2k) S_j V_{k−j}. A box M with
   I + [0, 1]·(h DF(B))·M strictly inside M proves W(s) ∈ M on [0, h] (Picard again, for
   the linear equation). Then
   J = Σ_{k<q} W_k(X; W(0) = I) + W_q(B; W(0) = M)
   contains D Φ_h(x₀) for every x₀ ∈ X (Lagrange per entry; the order-q coefficient of W at
   the intermediate time is linear in W there, which lies in M). Order q = 11.

4. **Mean value form and re-framing.** For the true state x(t) = x_c + A r* (r* ∈ r), the
   mean value theorem applied row by row on the segment from x_c to x(t), which lies in X,
   gives x(t + h) ∈ Y + (J A) r. The new centre is x_c′ = mid(Y). The new frame is
   A′ = D Q, where D = diag(1 (six times), 2^e (six times)) scales the velocity rows by a power
   of two near the fastest local frequency √((m_i + m_j)/|q_i − q_j|³), and Q is an
   approximately orthogonal dyadic matrix from a QR factorisation of mid(D⁻¹ J A) (columns
   sorted by size times width of r, Lohner's method). Without the scaling, the velocity rows
   are about 10⁵ times larger than the position rows during the close approach near t ≈ 15.83,
   and the box r wraps badly. The new box is r′ = A′⁻¹(J A) r + A′⁻¹(Y − x_c′) in interval
   arithmetic, with A′⁻¹ = Q⁻¹ D⁻¹ (D⁻¹ is an exact power-of-two shift, rounded outward) and
   Q⁻¹ replaced by an interval matrix that contains it: E = I − QᵀQ is computed exactly in integers, ε = ‖E‖_∞ is
   checked to be below 1/2, QᵀQ = I − E gives Q⁻¹ = Σ_{k≥0} Eᵏ Qᵀ, so every entry of
   Q⁻¹ − Qᵀ is at most ε/(1 − ε)·‖Qᵀ‖_∞ in absolute value. Then x(t + h) ∈ x_c′ + A′ r′.

The step size is chosen from the size of the remainder c_p(B) (target 1e−40); a step whose
remainder is too large, or whose a priori boxes cannot be validated, is rejected and retried
with a smaller h. Validity never depends on that choice.

## Checks in the program

- the energy of the initial box contains −769/60;
- every step: B validated, M validated, every squared pair distance on B bounded below by a
  positive number, ‖I − QᵀQ‖_∞ < 1/2;
- from t = 40, every 20 steps, the escape condition below on the enclosure of the current
  state; the integration stops at the first time T where it holds;
- at T: the energy of the final enclosure contains −769/60 (a consistency check);
- no escape condition by t = 90: exit with an error, nothing printed.

## The escape condition at T (proof)

Notation. Masses m1 = 3, m2 = 4, m3 = 5, G = 1. Binary separation r = q3 − q2, outer vector
R = q1 − (4q2 + 5q3)/9, ρ = |R|, a = 5/9, b = 4/9, f(x) = x/|x|³. Then q1 − q2 = R + a r and
q1 − q3 = R − b r, and the equations of motion give

  r̈ = −9 f(r) + τ,   τ = 3 [ f(R − b r) − f(R + a r) ],
  R̈ = −(4/3) [ 4 f(R + a r) + 5 f(R − b r) ] = −12 f(R) + P,
  P = −(4/3) [ 4 (f(R + a r) − f(R) − Df(R) a r) + 5 (f(R − b r) − f(R) + Df(R) b r) ]

(the first-order terms cancel because 4a = 5b = 20/9).

Two bounds on f. Df(x) = (I − 3 x̂ x̂ᵀ)/|x|³ has operator norm 2/|x|³. For a unit vector u,
D²f(x)[u, u] = (−6c u + (15c² − 3) x̂)/|x|⁴ with c = u·x̂, so |D²f(x)[u, u]| ≤ 18/|x|⁴. Hence
|f(x) − f(y)| ≤ 2|x − y| / m³ and |f(R + δ) − f(R) − Df(R)δ| ≤ 9|δ|² / m⁴, where m is the smallest
norm on the segment joining the two points.

Quantities read off the enclosure at T (rational, one-sided): ρ0 ≤ ρ(T); σ0 ≤ ρ̇(T) = R·Ṙ/ρ with
σ0 > 0; e_up ≥ e_b(T), where e_b = ½|ṙ|² − 9/|r| (binary energy per unit reduced mass) and
e_up < 0; c_lo ≤ |c(T)|, where c = r × ṙ. Set θ = 9/10 and

  r_max = 9/(θ |e_up|),  κ = 1 − a r_max/ρ0,  G = 12 + (80/3) r_max²/(κ⁴ ρ0²),
  h = σ0²/2 − G/ρ0,  v = a rational number with 0 < v ≤ √(2h),
  δe = 3 √(18 r_max) / (v κ³ ρ0²) (with √ rounded up),  δc = 3 r_max² / (v κ³ ρ0²).

The program checks: e_up < 0, κ > 0, h > 0, δe < (1 − θ)|e_up| and c_lo − δc > 0.

Claim. If these hold, the solution exists for all t ≥ T, and for every t ≥ T: |r(t)| < r_max,
|r(t)| ≥ (c_lo − δc)²/18 > 0, ρ(t) ≥ ρ0 + v (t − T), and |q1 − q2|, |q1 − q3| ≥ κ ρ(t) > 0. So there
is no collision after T, the distance from q1 to the centre of mass of bodies 2 and 3 tends to
infinity, and |q2 − q3| stays bounded.

Proof. Let I be the set of t ≥ T in the maximal interval of existence such that, on [T, t],
(i) |r| ≤ r_max, (ii) ρ ≥ ρ0, (iii) e_b < 0. T ∈ I: e_b(T) ≤ e_up < 0, ρ(T) ≥ ρ0, and
|r(T)| ≤ 9/|e_b(T)| ≤ 9/|e_up| < r_max (from ½|ṙ|² ≥ 0). On [T, t] ⊂ I:

1. Distances to body 1. For s ∈ [−b, a], |R + s r| ≥ ρ − a|r| ≥ ρ − a r_max ≥ κ ρ (as ρ ≥ ρ0).
   In particular |q1 − q2|, |q1 − q3| ≥ κρ > 0.
2. Perturbations. |τ| ≤ 3 · 2 |r| / (κρ)³ = 6|r|/(κρ)³ (Df bound on the segment from R − b r to
   R + a r, of length |r|). |P| ≤ (4/3)·9·(4a² + 5b²)|r|²/(κρ)⁴ = (80/3)|r|²/(κρ)⁴ ≤
   (80/3) r_max² / (κ⁴ ρ0² ρ²).
3. Outer motion. ρ̈ = (|Ṙ|² − ρ̇²)/ρ + R̂·R̈ ≥ R̂·R̈ ≥ −12/ρ² − |P| ≥ −G/ρ². Let
   W = ½ρ̇² − G/ρ. While ρ̇ ≥ 0, Ẇ = ρ̇ (ρ̈ + G/ρ²) ≥ 0. W(T) ≥ σ0²/2 − G/ρ0 = h > 0. If ρ̇
   ever fell to v on [T, t], take the first such time s1 > T; on [T, s1] ρ̇ > 0, so
   W(s1) ≥ h and ρ̇(s1)² ≥ 2h + 2G/ρ(s1) > 2h ≥ v², a contradiction. So ρ̇ > v and
   ρ(s) ≥ ρ0 + v (s − T) on [T, t].
4. Binary energy. ė_b = ṙ·τ. Since e_b < 0, ½|ṙ|²|r|² = e_b|r|² + 9|r| ≤ 9|r|, so
   |ṙ||r| ≤ √(18 r_max). Then |ė_b| ≤ √(18 r_max) · 6/(κρ)³ and, with
   ∫_T^∞ ds/(ρ0 + v (s − T))³ = 1/(2 v ρ0²), e_b(s) ≤ e_up + δe < θ e_up = −9/r_max. So e_b < 0
   strictly and |r| ≤ 9/|e_b| < r_max strictly.
5. Binary angular momentum. ċ = r × τ, |ċ| ≤ 6 r_max²/(κρ)³, so |c(s)| ≥ c_lo − δc > 0. With
   ½|ṙ|² ≥ ½ c²/|r|² and e_b < 0: c²/(2|r|²) < 9/|r|, so |r| > c²/18 ≥ (c_lo − δc)²/18.

Conditions (i)-(iii) therefore hold with strict inequalities at every t ∈ I with t > T (ρ ≥ ρ0 +
v(t − T) > ρ0), so by continuity I is open in the interval of existence; it is closed by
continuity. Hence I is the whole interval of existence. On it, every pair distance is bounded
below by a positive constant (5. and 1.), so the potential energy is bounded and, by conservation of
energy, so are the velocities: the solution cannot stop existing in finite time, and the interval of
existence is [T, ∞). The conclusions follow from 1., 3., 4. and 5. ∎

All quantities in the check are rational numbers derived from the interval enclosure of the
state at T with outward rounding; square roots are bounded by integer square roots in the safe
direction (√(2h) from below, √(18 r_max) from above).

## Result of the run

T = 2288909386288858327828467/37778931862957161709568 ≈ 60.5869, reached in 6500 steps (0
rejected), about 245 s on one desktop core. Certified lower bounds on the pair distances over
[0, T]: bodies 2-3 (masses 4, 5) ≥ 3.96 × 10⁻⁴, on the step from t ≈ 15.8299; bodies 1-3 ≥
6.90 × 10⁻²; bodies 1-2 ≥ 0.453. Largest width of the final enclosure: 2.0 × 10⁻¹³; its energy
enclosure contains −769/60. At T, q1 ∈ [1.2196472303948, 1.2196472303949] ×
[3.3297002304897, 3.3297002304898] (stderr lists all three bodies).

The escape condition at T, rounded here for reading (the program uses the exact rationals):
ρ0 = 4.728, σ0 = 3.123, e_up = −8.138, c_lo = 0.3399; r_max = 1.229, κ = 0.856, G = 15.36,
h = 1.626, v = 1.803; δe = 0.559 < (1 − θ)|e_up| = 0.814, and c_lo − δc = 0.3399 − 0.1794 > 0.
So for all t ≥ T: |q2 − q3| < 1.229, |q2 − q3| > (0.3399 − 0.1794)²/18 > 1.4 × 10⁻³, ρ(t) ≥
4.728 + 1.803 (t − T), and |q1 − q2|, |q1 − q3| ≥ 0.856 ρ(t).

## Controls

Each of these known-bad inputs was run and refused:

- escape condition on synthetic states: the initial state (at rest), an unbound binary
  (e_b ≥ 0), a slowly receding body 1 (h ≤ 0), an approaching body 1, body 1 too close to the
  binary (h ≤ 0 through κ), and a head-on binary with c = 0 are all refused; a far, fast
  receding body 1 with a circular binary is accepted (sanity);
- the program on [0, 5] with the escape condition tried at every step certifies nothing;
- a wrong force law (|d|⁻² in place of |d|⁻³ at order 0) fails the final energy check; a step
  of length 4 from t = 0 (through the first close approach) is refused by the a priori check,
  while a step of 2⁻¹⁰ is accepted; a box in which bodies 2 and 3 coincide is refused by the
  distance check; initial data with q1 = (1, 3.001) fails the initial energy check;
- the claim `{"interval": ["0", "0"]}` is refused by tools/physics_claim.py against this output,
  and `["1", "1"]` is certified.

The state at t ≈ 1.0033 agrees to all 15 printed digits with an independent arbitrary-precision
Taylor integration (mpmath `odefun`, 30 digits); later times were not cross-checked
independently. The step-wise enclosure was also run with different orders and tolerances
(p = 36, 40, 52; q = 10, 12; P = 256): each reached an escape time between 60.52 and 60.59 with
the condition satisfied.

## Reproducing

`python3 -I run.py` (Python 3.12, standard library only; no NumPy or mpmath needed). Progress
goes to stderr; the last stdout line is `{"interval": ["1", "1"]}`.

## References

- Szebehely, V. and Peters, C. F., Complete solution of a general problem of three bodies,
  Astron. J. 72 (1967) 876.
- Moore, R. E., Interval Analysis, Prentice-Hall, 1966 (interval Taylor methods, a priori
  enclosures).
- Lohner, R. J., Enclosing the solutions of ordinary initial and boundary value problems, in
  Computer Arithmetic: Scientific Computation and Programming Languages, Teubner, 1987 (QR
  representation against the wrapping effect).
- Nedialkov, N. S., Jackson, K. R. and Corliss, G. F., Validated solutions of initial value
  problems for ordinary differential equations, Appl. Math. Comput. 105 (1999) 21–68.
