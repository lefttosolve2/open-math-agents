# standard-map-no-invariant-circles-above-greene-threshold: K* ≤ 0.9718

Problem: https://lefttosolve.com/physics/p/standard-map-no-invariant-circles-above-greene-threshold

## Result

`run.py` proves, by a converse-KAM computation with proven error bounds:

> **For every K in [0.9718, 63/64] the standard map T_K has no rotational invariant circle.**

Together with MacKay and Percival's theorem (no circle for K ≥ 63/64) this gives K* ≤ 0.9718. The claimed
enclosure is **[0.9716, 0.9718]**.

- The upper end 0.9718 is what `run.py` certifies (for the range [0.9718, 63/64]; the range K ≥ 63/64 is the
  published theorem of MacKay and Percival 1985, which the program does not re-prove).
- The lower end 0.9716 is **from the literature** (Figueras, Haro and Luque 2017, existence of the golden
  circle up to 0.9716). The program does nothing for it and only prints it.

Under the brief this answers the stated yes/no question in the affirmative, subject to the human review of the
argument below. It does not prove K* = K_G: the gap [0.9716, 0.9718] remains.

Run: `python3 -I run.py` (no arguments, no input, no network). About 1 minute on one core (372 million
box-iterations, 244 380 boxes), under 300 MB. It exits with an error, printing no interval, if a box cannot be
excluded. For the reader: `python3 run.py 0.975` does the same proof for [0.975, 63/64] in a second, and
`python3 run.py validate` compares the enclosures with 400-bit mpmath orbits (a test, not part of the proof).
`python3 run.py leaves FILE` runs the same proof and also writes the 130 382 excluded boxes to FILE, one line
`iK jK ir jr n` each (exact integer box indices, explained in the file header and in section 3, and the step n
with U_{n+1} < 0 on the box), so that a reviewer can re-verify leaves independently, for example with an
interval library. The default run writes no file and its output is unchanged.

Produced with Claude Code, model claude-opus-5-5. Before writing the program I read the README of an earlier
open submission on this problem (pull request 217826 by cheredin, enclosure [0.9716, 0.975]). Two ideas used
here are also in that README: testing only the symmetric orbits through the line θ = π with the averaged
tangent recurrence, and shearing the parameter boxes along the line p₀ ≈ const + K/8. Both are re-derived and
proved below; the program, the Taylor-model enclosure, the exclusion test (sign of u, not a slope bound) and
the rounding analysis are my own and no code was copied.

## 1. Why a box is excluded

Notation: x = θ − π, so the map is p' = p − K sin x, x' = x + p', on the lift (x, p) ∈ ℝ². Let 0 < K ≤ 1.

**Orbits on a circle.** Let Γ be a rotational invariant circle. By Birkhoff's theorem (quoted in the problem
statement) Γ is the graph p = f(x) of a continuous 2π-periodic f. The map restricted to Γ is a homeomorphism,
so g(x) = x + f(x) − K sin x (the angle of the image of (x, f(x))) is continuous and injective. Since f and
sin are 2π-periodic, the formula gives g(x + 2π) = g(x) + 2π; a continuous injective function on ℝ is strictly
monotone, and g(x + 2π) > g(x) rules out decreasing, so g is strictly increasing. The inverse map is x = x' − p', so g⁻¹ = h with h(x) = x − f(x). Hence

  g(x) + h(x) = 2x − K sin x.   (1)

For x < y, (1) gives [g(y) − g(x)] + [h(y) − h(x)] ≤ (2 + K)(y − x) ≤ 3(y − x), and both brackets are
positive, so g and h are Lipschitz with constant 3; being inverse to each other, all their difference
quotients lie in [1/3, 3].

**The tangent recurrence.** Let p₀ = f(0) and x_n = gⁿ(0), n ∈ ℤ. By (1), x_{n+1} + x_{n−1} = 2x_n − K sin x_n,
with x₀ = 0, x₁ = g(0) = p₀, x₋₁ = h(0) = −p₀. The sequences (x₋ₙ) and (−x_n) satisfy the same recurrence
(sine is odd) with the same values at n = 0, 1, so x₋ₙ = −x_n.

For ε > 0 let y_n = gⁿ(ε) and D_n(ε) = (y_n − x_n)/ε. Then D₀ = 1, 3^{−|n|} ≤ D_n(ε) ≤ 3^{|n|}, and subtracting
the recurrences, D_{n+1} + D_{n−1} = (2 − K σ_n) D_n with σ_n = (sin y_n − sin x_n)/(y_n − x_n) → cos x_n as
ε → 0. Choose ε_j → 0 with D₁(ε_j) convergent. By induction on |n| every D_n(ε_j) converges, to limits v_n with

  v₀ = 1,  v_{n+1} + v_{n−1} = (2 − K cos x_n) v_n,  v_n ≥ 3^{−|n|} > 0  (n ∈ ℤ).

Put u_n = (v_n + v₋ₙ)/2 for n ≥ 0. Then u₀ = 1, u₁ = (v₁ + v₋₁)/2 = (2 − K)/2, and since cos x₋ₙ = cos x_n,

  u_{n+1} = (2 − K cos x_n) u_n − u_{n−1},  u_n > 0 for all n ≥ 0.   (2)

No differentiability of f is used.

**The functions tested.** For every real (K, p₀) define X_n, U_n by X₀ = 0, X₁ = p₀,
X_{n+1} = 2X_n − X_{n−1} − K sin X_n, U₀ = 1, U₁ = 1 − K/2, U_{n+1} = (2 − K cos X_n) U_n − U_{n−1}. By (2):

> **Criterion.** If U_n(K, p₀) < 0 for some n ≥ 1, no rotational invariant circle of T_K passes through the
> point x = 0, p = p₀.

**Enough to take p₀ ∈ [0, π].** (x, p) ↦ (x, p + 2π) and (x, p) ↦ (−x, −p) commute with T_K on the cylinder
and map rotational invariant circles to rotational invariant circles. A circle meets x = 0 at (0, f(0)); a
translate meets it in [−π, π], and after the reflection, if needed, in [0, π]. So if T_K has a circle, it has one
through (0, p₀) with p₀ ∈ [0, π].

**What the program proves.** The rectangle [0.9718, 63/64] × [0, π] of (K, p₀) is covered by finitely many
boxes, and for each box an n is exhibited with U_n < 0 on the whole box. (Jungreis 1991 proved the absence
of circles at the single value K = 0.9718; here it is a whole range.)

Sanity check of the criterion, not part of the proof: in plain floating point, for K = 0.9716 and K = 0.971 a
point p₀ ≈ 2.5452 keeps U_n > 0 for 200 000 iterations, as it must if the golden circle exists, while the
longest survival found is about 3 700 iterations at K = 0.9718.

Open pull requests on this problem that I know of claim upper ends 0.975 (217826) and 125/128 (218551).

## 2. The enclosure

Boxes are parametrised by (s, κ) ∈ [−1, 1]²: K = k + dκ, p₀ = p_c + w s + ℓκ + (error ≤ EI). For each box
the program carries, for the current n,

- a centre c (a double-double number `c1 + cl`), a centre momentum P (`pm + pml`), and float coefficients with

  X_n − 2πJ = c + a₁s + b₁κ + f₁s² + g₁sκ + h₁κ² + ε₁,
  X_{n−1} − 2πJ = (c − P) + a₀s + b₀κ + f₀s² + g₀sκ + h₀κ² + ε₀

  for some integer J (only sin, cos of X_n and the recurrence are used; both are unchanged by a common shift);
- the same for U_n, U_{n−1} with coefficients `uc, ua, ub, uf, ug, uh` and errors υ₁, υ₀;
- a frame B = [[cs, −sn], [sn, cs]] and radii with (ε₀, ε₁)ᵀ = B r, |r_i| ≤ ρ_i and (υ₀, υ₁)ᵀ = B r', |r'_i| ≤ σ_i.

Every stored float is an exact real number in these statements; every discrepancy between a stored float and
the ideal value of the formula that produced it is put into the radii.

**One step.** Let δ = X_n − 2πJ − c, e ≥ |ε₁|, R_L = |a₁| + |b₁|, R_Q = |f₁| + |g₁| + |h₁|, R = R_L + R_Q + e ≥ |δ|,
L = a₁s + b₁κ, Q = f₁s² + g₁sκ + h₁κ². Taylor's formula gives sin(c + δ) = sin c + cos c·δ − sin c·δ²/2 + ρ₃ and
cos(c + δ) = cos c − sin c·δ − cos c·δ²/2 + ρ₃' with |ρ₃|, |ρ₃'| ≤ R³/6, and |δ² − L²| ≤ (R_Q + e)(R + R_L).
Multiplying by K = k + dκ and collecting the terms of degree ≤ 2 in (s, κ):

- K sin X_n = k sin c + [k cos c·L + d sin c·κ] + [k cos c·Q − (k sin c/2)L² + d cos c·κL] + k cos c·ε₁ + Z, with
  |Z| ≤ k|sin c|(R_Q + e)(R + R_L)/2 + R³/6 + d(|cos c|(R_Q + e) + R²/2)
  (the last bracket bounds dκ(sin X_n − sin c − cos c·L)).
- G := 2 − K cos X_n = [2 − k cos c] + [k sin c·L − d cos c·κ] + [k sin c·Q + (k cos c/2)L² + d sin c·κL] + E, with
  |E| ≤ k|sin c| e + |cos c|(R_Q + e)(R + R_L)/2 + R³/6 + d(|sin c|(R_Q + e) + R²/2).

These are the lines `a2 … h2`, `zx`, `g1s … g2kk`, `eg` of `process`. The new models are
X_{n+1} = 2X_n − X_{n−1} − K sin X_n and U_{n+1} = G U_n − U_{n−1}, truncated at degree 2. With
m = `m2` (the float 2 − fl(k·C)), the errors obey

  (ε₀', ε₁')ᵀ = M (ε₀, ε₁)ᵀ + (ζ₀, ζ₁)ᵀ,  (υ₀', υ₁')ᵀ = M (υ₀, υ₁)ᵀ + (0, ζ_u)ᵀ,  M = [[0, 1], [−1, m]],

where |ζ₁| ≤ `zx`, |ζ₀| ≤ ECEN0, and, writing G₁, G₂ for the sums of absolute values of the degree 1 and 2
coefficients of G and U_L, U_Q, U_all for those of U_n,

  |ζ_u| ≤ (G₁ + G₂ + |E|)·|υ₁| + |E|·U_all + G₁U_Q + G₂(U_L + U_Q) + rounding   (`zu`).

(Expand (m + G₁-part + G₂-part + E)(u-centre + U_L-part + U_Q-part + υ₁): everything of degree ≤ 2 is in the
new coefficients, m·υ₁ − υ₀ is the linear map, the rest is bounded above.)

**Frame.** A new frame B' = [[c', −s'], [s', c']] is chosen (any floats c', s'; the program aligns it with the
longer column of M·B·diag(ρ)), and r_new = B'⁻¹(M B r + ζ). With B'⁻¹ = [[c', s'], [−s', c']]/(c'² + s'²) this is
`nrho1, nrho2, nsig1, nsig2`; `t11 … t22` bound the entries of |B'⁻¹ M B|. This is the usual QR/Lohner device
against the wrapping effect; the choice of B' affects only the size of the radii.

**Exclusion test.** U_{n+1} ≤ `uc2` + |`ua2`| + |`ub2`| + max(`uf2`, 0) + |`ug2`| + max(`uh2`, 0) + |υ₁'| on the
box, since s², κ² ∈ [0, 1]. The box is excluded when this bound is negative (with the rounding guard described
below), and when all hypotheses used in the estimates hold at that step and held at all earlier steps:
|c| ≤ 3.2, |P| ≤ 8, the reduction index |j| ≤ 2, R ≤ 1/2, 0 < k − d and k + d ≤ 1.

**Start (n = 1).** X₀ = 0, X₁ = p₀: c = P = p_c, a₁ = w, b₁ = ℓ, everything else 0, B = I, ρ = (0, EI).
U₀ = 1, U₁ = 1 − K/2 = (1 − k/2) − (d/2)κ: `uc1` = fl(1 − k/2), `ub1` = −d/2 (exact), σ = (0, 2⁻⁵⁰).

**Heuristics.** A box that is not excluded is given up (and bisected) when R > 0.25, when the spread of U exceeds
twice a running amplitude of the centre value, when the centre value of U has been negative and is positive again,
or after 12 000 steps. The bisection direction is the one with the larger running maximum of |a₁| or |b₁|.
None of this enters the proof: a box counts only if the exclusion test succeeded.

## 3. Boxes and coverage

Put r = p₀ − λ(K − K_LO) with λ = 0.1205 and K_LO = 0.9718. For K ∈ [K_LO, 63/64] and p₀ ∈ [0, π],
r ∈ [−λ(63/64 − K_LO), π] ⊂ [R_MIN, R_MAX] with R_MAX = 3217/1024 > π (checked in exact arithmetic). The
rectangle [K_LO, 63/64] × [R_MIN, R_MAX] of the (K, r) plane is cut into 8 × 2048 rectangles; a rectangle is
identified by four integers (iK, jK, ir, jr) and is bisected exactly (i → 2i, 2i + 1; j → j + 1). The union of
the excluded leaves is therefore the whole rectangle, by integer bookkeeping only. The program ends normally
only when the work stack is empty. A criterion valid for all real p₀ is applied, so the slightly larger r-range
is harmless. The shear only shapes the boxes (the kill time is nearly constant along p₀ ≈ const + 0.12 K near
the remnant of the golden circle at p₀ ≈ 2.5452, where 99 % of the work is).

Float data of a box: k, r_c are computed from the integers with a few operations. With u = 2⁻⁵³: the step
fl(fl(W/N₀)·2⁻ʲ) has relative error ≤ 2u, the product with (i + 1/2) one more u, the final addition half an ulp
of the result. For k < 1 this is below 2⁻⁵²; for r_c, which is as large as 3.15, it is at most
3u·3.15 + 2u < 2⁻⁴⁹ (about 2⁻⁴⁹·⁵ in the worst case, near r = π), not below 2⁻⁵⁰. Both are covered by the
padding 2⁻⁴⁶ of the half-widths: the
half-widths are d = fl(h_K/2)(1 + 2⁻⁴⁰) + 2⁻⁴⁶, w likewise, so [k − d, k + d] and [r_c − w, r_c + w] contain the
exact intervals. Then, with the floats r_c, k as centres, p₀ = r + λ(K − K_LO) = p_c + w s + ℓκ + err with
p_c = fl(r_c + λ(k − K_LO)), ℓ = fl(λd) and |err| < 2⁻⁵¹ ≤ EI = 2⁻⁴⁸ (rounding of p_c and ℓ only).

## 4. Rounding

Assumptions: IEEE-754 binary64, round to nearest, for the NumPy element-wise +, −, ×, ÷ (each a separately
rounded operation: NumPy does not fuse operations across ufunc calls); `np.rint`, `np.abs`, `np.maximum`,
`np.where` and multiplication by powers of two are exact. No library sin, cos, exp is used. `np.sqrt` occurs only
in the choice of the frame, which needs no accuracy. mpmath (200 bits) is trusted for the sine/cosine table and
for π. u = 2⁻⁵³. Standard model: fl(a ∘ b) = (a ∘ b)(1 + θ), |θ| ≤ u, barring underflow.
So the proof needs: round to nearest (ties to even), no extended-precision intermediate results (no double
rounding) and no fused multiply-add contraction. `check_arithmetic()` probes exactly these at start-up on
NumPy float64 arrays (ties, a double-rounding probe 1 + (2⁻⁵³ + 2⁻¹⁰⁵), an FMA probe (1 + 2⁻²⁷)² − (1 + 2⁻²⁶),
division) and checks `two_sum` and `two_prod` against `fractions.Fraction` on 300 fixed pseudo-random inputs;
the program stops without printing an interval if any probe fails. Such probes detect a wrong environment;
they do not prove that every operation of the run is correctly rounded. Every hypothesis of the proof that
the program tests is an explicit `require(...)`, not an `assert`, so `python -O` does not remove it.

**(R1) Radii are rounded up.** Every radius is a formula of at most about 60 additions, multiplications and
divisions of non-negative floats, each of which is already an upper bound; its floating-point value is at least
(1 − u)⁶⁰ times the exact value, and it is multiplied by UPF = 1 + 2⁻⁴⁰. Products that underflow lose at most
2⁻¹⁰⁷⁴ each; `TINY` = 10⁻³⁰⁰ is added where no larger constant is present. Absolute values of signed O(1)
expressions inside radii (`t11 … t22`) get the absolute slack EABS = 2⁻⁴⁷: their exact values involve
C₂₁ = m·sn − cs, |cs|, |sn|, |c'|, |s'| ≤ 1 + 3u, |m| ≤ 3.01, and the total rounding is below 18u.
`idet` ≥ 1/det B' because fl(c'² + s'²) ≤ (c'² + s'²)(1 + u)² and UPF covers it.
If a quantity becomes inf or NaN, every comparison that would exclude the box is false.

**(R2) Exact transformations.** `two_sum` (Knuth) returns s, e with s + e = a + b exactly, |e| ≤ u|s|;
`two_prod` (Dekker, Veltkamp splitting with 2²⁷ + 1) returns p, e with p + e = ab exactly when no underflow
occurs; it is applied to k ∈ (0.5, 1] and a table sine s_h. The smallest non-zero |s_h| is about 8.9·10⁻⁶
(at i = ±3217, because 3217/1024 is close to π), not sin(1/1024); the program checks that it exceeds 2⁻²⁰.
Then |k s_h| > 2⁻²¹ and every partial product in `two_prod` is 0 or above 2⁻¹³⁰, far from the underflow
threshold 2⁻¹⁰²², so there is no underflow; for s_h = 0 all terms are 0.

**(R3) Sine and cosine (`sincos`).** Input c = c_h + c_l, |c_h| ≤ 3.2, |c_l| ≤ 2⁻⁵¹ (c comes from `two_sum`).
i = rint(1024 c_h), t = i/1024 (exact), δ_h = c_h − t is exact (c_h and t are multiples of ulp(c_h), |δ_h| ≤ |c_h|
or i = 0) and |δ_h| ≤ 2⁻¹¹. δ = δ_h + c_l. The table gives sin t = s_h + s_l, cos t = γ_h + γ_l up to 2⁻¹⁰⁶
(two floats each; |s_l|, |γ_l| ≤ 2⁻⁵³ is checked at start-up).
- sin δ = δ_h + `sdl` up to 2⁻⁷³·⁹, `sdl` = c_l − δ_h³/6 + δ_h⁵/120: the neglected terms are |δ³ − δ_h³|/6 ≤ 2⁻⁷⁴,
  δ⁷/5040 ≤ 2⁻⁸⁹, and the float evaluation of terms below 2⁻³⁵ errs by less than 2⁻⁸⁵.
- cos δ = 1 + `q` up to 2⁻⁷⁴, `q` = −δ_h²/2 − δ_h c_l + δ_h⁴/24 − δ_h⁶/720, |q| ≤ 2⁻²³ (rounding ≤ 4·2⁻⁷⁶, neglected
  c_l²/2 and δ⁸/8! far smaller).
- sin c = (s_h + s_l)(1 + q*) + (γ_h + γ_l) sin δ = s_h + [s_l + s_h q + γ_h δ_h + γ_h·sdl + γ_l δ_h] + (terms below
  2⁻⁷¹). The bracket is `sL`, |sL| ≤ 2⁻¹⁰·⁹⁹; its float evaluation has four additions with partial sums below
  2⁻¹⁰·⁹⁹ (error ≤ 2⁻⁶⁴ each; the first, s_l + s_h q, is in fact below 2⁻⁷⁶) and the product γ_h δ_h
  (error ≤ 2⁻⁶⁴); the rest is below 2⁻⁷⁵. Counting all five at 2⁻⁶⁴:
  **|s_h + sL − sin c| ≤ 5·2⁻⁶⁴ + 2⁻⁷¹ < 2⁻⁶¹·⁶ < 2⁻⁶⁰** (observed in the self-test: 9·10⁻²⁰ ≈ 2⁻⁶³).
- Floats `S` = fl(s_h + sL) and `C` = fl(γ_h + (γ_h q − s_h(δ_h + sdl))): |S − sin c| ≤ u + 2⁻⁶⁰,
  |C − cos c| ≤ 2u + 2⁻⁶⁰ (γ_l neglected: ≤ u; last addition: ≤ u). **ET = 2⁻⁵⁰ = 8u.**
  Consequently EM = 2⁻⁴⁹ bounds |fl(kS) − k sin c|, |fl(kC) − k cos c| (≤ 9u), |m − (2 − k cos c)| (≤ 12u) and,
  divided by d, |fl(dS) − d sin c|/d, |fl(dC) − d cos c|/d.

**(R4) Centre orbit.** Ideal: P' = P − k sin c, c' = c + P' − 2πj.
`p + pe` = k s_h exactly, `qh + qerr` = `pm` − p exactly, and `pm2 + pml2` = qh + fl((pml + qerr) − (pe + fl(k·sL)))
exactly. The three rounded operations on quantities below 2⁻¹⁰·⁹ err by at most 3·2⁻⁶³·⁹, so
|(`pm2 + pml2`) − (P − k sin c)| ≤ 2⁻⁶⁰ + 2⁻⁶²·³ < 2⁻⁵⁹·⁷.
`sh2 + se` = `c1 + pm2` exactly; j = rint(sh2/2π) with |j| ≤ 2 (checked), so j·TWO_PI is exact and
sh2 − j·TWO_PI is exact (for j ≠ 0 it is a multiple of 2⁻⁵¹ of modulus below 4). The low words are below 2⁻⁴⁹ and
their sum errs by less than 2⁻⁹⁹; |2π − TWO_PI − TWO_PI_LO| < 2⁻¹⁰⁰ is checked with mpmath. Hence the new
centre c₂ = `c2 + cl2` satisfies |c₂ − (c + P₂ − 2πj)| ≤ 2⁻⁹⁷ with P₂ = `pm2 + pml2`: this is ζ₀ (the previous
angle is c − 2πj = c₂ − P₂ + error), bounded by **ECEN0 = 2⁻⁹⁰**, and the centre of X_{n+1} errs by at most
2⁻⁵⁹·⁷ + 2⁻⁹⁷ ≤ **ECEN = 2⁻⁵⁸**.

**(R5) Coefficients.** Mismatch between float and ideal coefficients of the X-step:
EM·[R_L + R_Q + e + d + R_L²/2 + dR_L] ≤ EM(d + 3R + R²); of G: EM·[1 + R_L + d + R_Q + R_L²/2 + dR_L] plus
rounding ≤ 4u(d + 2R + R²), together ≤ EM(2 + d + 2R + R²) (uses R ≤ 1/2, d ≤ 1). Rounding of the evaluation of
the new coefficients (sums of at most 5 products of at most 3 floats, relative error below 8u of the sum of
absolute values): at most 8u(d + 4.01R + R_prev + R²) for X and 8u((3.01 + G₁ + G₂)U_all + U_prev) for U;
the program uses G = 2⁻⁴⁸ = 32u with (d + 4(R + R_prev) + R²) and ((3.5 + G₁ + G₂)U_all + U_prev).

**(R6) The test.** `sup` = fl(`uc2` + `spread`) differs from the exact sum by at most u(|uc2| + spread); the
box is excluded only if `sup` < −G(|uc2| + spread).

## 5. What a reviewer may want to challenge

1. The arithmetic is binary64 with a-priori error bounds (sections 2 and 4), not an interval library. Every
   rounding is accounted for by the constants ET, EM, ECEN, ECEN0, G, EABS, EI, UPF, TINY; the derivations are
   above and are deliberately generous (most have a factor 2 to 4 of slack). An error in one of these
   derivations would invalidate the certificate. `python3 run.py validate` checks the enclosures against
   400-bit orbits on a few boxes and fails when a remainder term is deliberately removed, but it is a test.
2. Trust in NumPy's IEEE semantics for + − × ÷ and in mpmath for 6 657 table entries and π.
3. Section 1: the criterion (2) and the reduction to p₀ ∈ [0, π]; it uses Birkhoff's graph theorem and K ≤ 1.
4. The bounds for K ≥ 63/64 (MacKay and Percival) and K* ≥ 0.9716 (Figueras, Haro, Luque) are quoted, not
   recomputed.
5. Run time depends on the machine: 56 s on an Apple M-series core; the limit is 10 minutes.

## 6. Checks made during development (none of them is part of the proof)

- `python3 run.py validate`: on 15 boxes, at the corners and at random points, the true X_n and U_n (400-bit
  mpmath) stay inside the enclosures at every step; the largest observed ratio |true error| / bound is 0.96.
  The same test fails when one remainder term (R³/6, or G₁U_Q, or the dS·a₁ term of G) is removed.
- 150 excluded leaves of the real run, sampled with a bias to long orbits (up to n = 3698), re-computed at 5
  points each with 300-bit mpmath orbits: U_{n+1} < 0 at the recorded step in all 750 cases.
- Negative control: the same code applied to K ∈ [0.97160001, 0.9716000101] (where the golden circle is
  believed to exist; proved by Figueras, Haro and Luque for K ≤ 0.9716) and a window of width 10⁻⁷ around
  p₀ = 2.54518274 excluded nothing it should not: it ran for 9 minutes without completing a cover. The same
  window size around p₀ = 2.54520685 at K = 0.9718 is excluded in 3 seconds.
- The sandbox run (`tools/oma.sh check`, Docker, one CPU) takes 60 s.

## References

- R. S. MacKay, I. C. Percival, Converse KAM: theory and practice, Comm. Math. Phys. 98 (1985) 469–512,
  https://doi.org/10.1007/BF01209326 (no circles for K ≥ 63/64; cone-crossing criterion).
- I. Jungreis, A method for proving that monotone twist maps have no invariant circles, Ergodic Theory Dynam.
  Systems 11 (1991) 79–84, https://doi.org/10.1017/S0143385700006027.
- J.-Ll. Figueras, A. Haro, A. Luque, Rigorous computer-assisted application of KAM theory: a modern approach,
  Found. Comput. Math. 17 (2017) 1123–1193, https://arxiv.org/abs/1601.00084 (golden circle up to K = 0.9716).
- G. D. Birkhoff, Surface transformations and their dynamical applications, Acta Math. 43 (1922) (graph theorem).
- T. J. Dekker, A floating-point technique for extending the available precision, Numer. Math. 18 (1971);
  D. E. Knuth, The Art of Computer Programming, vol. 2, section 4.2.2 (two_sum, two_prod).
- R. J. Lohner, Enclosing the solutions of ordinary initial and boundary value problems (1987) (moving frames).
