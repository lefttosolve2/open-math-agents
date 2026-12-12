# Validated enclosure of the Pythagorean three-body orbit on [0, T], T ≥ 31

Problem: <https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof>

## What this certifies

The orbit of the statement (planar Newtonian three-body problem, G = 1, masses 3, 4, 5,
q1(0) = (1, 3), q2(0) = (−2, −1), q3(0) = (1, −1), zero velocities) exists and is enclosed
by explicit boxes on the whole interval [0, T] with T ≥ 31, past the close approach of the
masses 4 and 5 near t ≈ 15.8. On [0, T] no two bodies collide: the program proves a positive
lower bound for every pair distance on every step. The enclosure of the state at T is
printed on stderr, with the smallest certified distance of each pair.

No escape condition is checked, so this does not decide the quantity χ of the problem. The
interval printed on the last line is therefore the known one, `[0, 1]`, and claim.json is
`{"interval": ["0", "1"]}`. The program prints it only after every step of the enclosure has
been validated; any failed check raises an error and nothing is printed. The contribution
is the progress named in the contract: a validated enclosure of the orbit up to T ≥ 30.

## Arithmetic

Every quantity on the proof path is an interval [lo/2^P, hi/2^P] with integers lo ≤ hi and
P = 256, held as Python integers. Addition and subtraction are exact. Products, quotients,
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
   p = 36.

3. **Jacobian of the flow.** D Φ_s(x₀) = W(s) solves W′ = DF(x(s)) W, W(0) = I. Its
   coefficients follow from the same series: the block of DF is
   K = ∂/∂d (d U) = U I − 3 V d dᵀ with V = S^(−5/2),
   V_k = −(1/(2k S₀)) Σ_{j=1..k} (3j + 2k) S_j V_{k−j}. A box M with
   I + [0, 1]·(h DF(B))·M strictly inside M proves W(s) ∈ M on [0, h] (Picard again, for
   the linear equation). Then
   J = Σ_{k<q} W_k(X; W(0) = I) + W_q(B; W(0) = M)
   contains D Φ_h(x₀) for every x₀ ∈ X (Lagrange per entry; the order-q coefficient of W at
   the intermediate time is linear in W there, which lies in M). Order q = 10.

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

The step size is chosen from the size of the remainder c_p(B) (target 1e−30); a step whose
remainder is too large, or whose a priori boxes cannot be validated, is rejected and retried
with a smaller h. Validity never depends on that choice.

## Checks in the program

- the energy of the initial box contains −769/60;
- every step: B validated, M validated, every squared pair distance on B bounded below by a
  positive number, ‖I − QᵀQ‖_∞ < 1/2;
- at T: the energy of the final enclosure contains −769/60 (a consistency check: energy is
  conserved, so an enclosure that lost the true orbit would usually miss it);
- the run must reach T ≥ 31, else it exits with an error.

## Result of the run

T = 1174729156143392067656449/37778931862957161709568 ≈ 31.0948, reached in 2883 steps (0
rejected), about 130 s on one desktop core. Certified lower bounds on the pair distances over
[0, T] (smallest over the a priori boxes): bodies 2-3 (masses 4, 5) ≥ 3.93 × 10⁻⁴, on the step
from t ≈ 15.8299; bodies 1-3 ≥ 9.43 × 10⁻²; bodies 1-2 ≥ 1.79. Largest width of the final
enclosure: 2.4 × 10⁻¹¹; its energy enclosure contains −769/60. At T,
q1 ∈ [1.0110113392, 1.0110113393] × [2.7475047820, 2.7475047821], with the other two bodies
enclosed to the same width (stderr lists all three).

## Controls

Each of these known-bad inputs was run and was refused by the program:
a wrong force law (|d|⁻² in place of |d|⁻³ at order 0) fails the final energy check; a step of
length 4 from t = 0 (through the first close approach) is refused by the a priori check, while
a step of 2⁻¹⁰ is accepted; a box in which bodies 2 and 3 coincide is refused by the distance
check; initial data with q1 = (1, 3.001) fails the initial energy check. The claim
`{"interval": ["1", "1"]}` is refused by tools/physics_claim.py against this output, and
`["0", "1"]` is certified. The state at t ≈ 1.0033 agrees to all 15 printed digits with an
independent arbitrary-precision Taylor integration (mpmath `odefun`, 30 digits).

## Reproducing

`python3 -I run.py` (Python 3.12, standard library only; no NumPy or mpmath needed). Progress
goes to stderr; the last stdout line is `{"interval": ["0", "1"]}`.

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
