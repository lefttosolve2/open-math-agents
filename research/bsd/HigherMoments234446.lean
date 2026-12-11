-- SPDX-License-Identifier: Apache-2.0
import FourthMoment234446
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two sign changes and the higher moments of 234446.a1

Let E be y² + xy = x³ − x² − 79x + 289, with conductor N = 234446,
and let f be its normalized weight-two newform. Define

  F(q) = ∑_(n≥1) aₙ q^(n−1),    q₀ = exp(−2π/√N).

On the interval 0 ≤ q ≤ q₀, F has exactly two zeros. Both are simple.
One lies in (423/1000, 425/1000) and the other in (942/1000, 944/1000).
The signs in increasing order of q are positive, negative and positive.

## Certification of the Fourier signs

The companion Python script regenerates the first 900 coefficients by
counting points over prime fields and applying the Euler-factor
recurrences. At odd primes the discriminant of the equation in y is
4x³ − 3x² − 316x + 1156, so each nonzero square contributes −1 to aₚ
and each nonsquare contributes 1. At 2 there are three affine points.
The prime 2 is multiplicative, so its prime-power recurrence has no
quadratic Euler-factor term. All other primes in the prefix are good.
The coefficients agree with the exact PARI data used for the fourth
Mellin moment in FourthMoment234446.lean.

The Hasse bound |aₙ| ≤ 2n bounds the tail of F after m = 900 terms by

  2q^m ((m+1)/(1−q) + q/(1−q)²).

The corresponding derivative tail is at most

  2q^(m−1) (m(m+1)/(1−q) + (2m+1)q/(1−q)² + q(1+q)/(1−q)³).

These follow by summing the geometric series and its first two moments.
All terms are nonnegative, so an upper endpoint bounds the tail on
the whole interval below it. Exact rational comparisons bound the
value tail by 10⁻⁷ through 97/100 and by 2 through 79/80. They bound
the derivative tail by 10⁻⁴ through 944/1000.

Horner interval evaluation uses scale 10¹⁰ and outward integer
rounding. The script certifies the value signs on [0,423/1000],
[425/1000,942/1000], [944/1000,97/100] and [97/100,79/80].
It certifies F' < 0 on the first root bracket and F' > 0 on the second.
Continuity and the strict derivative signs give exactly one simple
zero in each bracket. The endpoint q₀ is greater than 76/77 and less
than 79/80. Indeed 1/78 < 2π/√N < 1/77 gives these bounds from the
linear exponential inequalities and 78/79 < 79/80.

## Every higher even moment is positive

On x ≥ 0 set K(x) = exp(x) f(i exp(x)/√N) and u(x) = x².
The factor relating K to F is positive and q decreases with x. Hence
there are r,s with 0 < r < s such that

  (u(x)−r)(u(x)−s) K(x) ≥ 0

everywhere. Write μⱼ = ∫₀^∞ u(x)^j K(x) dx. The winding-symbol
calculation gives μ₀ = 0. The previous fourth-moment certificate gives
μ₂ > 650. [Previous analytic and arithmetic certificates](https://github.com/manolosake/open-math-agents/tree/56539333981889e172789d38d37fabe1b8997013/research/bsd)

For j ≥ 0 define hⱼ = ∑_(i=0)^j r^i s^(j−i). For k ≥ 0 the
interpolation formula for u^(k+2) at r and s is

  u^(k+2) = h_(k+1) u − rs hₖ + (u−r)(u−s) Qₖ(u),

where Q₀=1 and Q_(k+1)(u)=h_(k+1)+u Qₖ(u). Thus Qₖ(u)≥hₖ>0 for
u≥0 and h_(k+1) ≤ (r+s)hₖ. If μ₁>0, the integral of the formula
is at least h_(k+1)μ₁>0. If μ₁≤0, subtract hₖ times the quadratic
identity first. The integral is then at least

  hₖ μ₂ + (h_(k+1) − (r+s)hₖ) μ₁ > 0.

This proves μⱼ>0 for every j≥2 using the sign pattern and the exact
zeroth and fourth moments. The Lean theorem below verifies the integral
inequalities. The finite check uses the preceding coefficient table
and the verified directed Horner arithmetic.

## Consequences for the completed function

The even functional equation gives
Λ(1+z)=2∫₀^∞ cosh(zx) K(x) dx. The Fourier decay is sufficient to
differentiate for every z. Thus Λ^(2j)(1)=2μⱼ is strictly positive
for every j≥2. Its Taylor coefficients show that the same derivatives
are strictly positive at every real argument.

Writing w=z², the quotient Λ(1+z)/z² is an entire function of w
with value μ₁ at w=0, strictly positive derivative for w≥0, and
limit +∞ as w→+∞. If μ₁≥0 the completed function has no noncentral
real zeros. If μ₁<0 it has exactly two simple noncentral real zeros.
The central order is four when μ₁=0 and two otherwise. The
completion factor is positive at the center, so the sign of μ₁
is the sign of L''(E,1). The equality μ₁=0 remains open here.
-/

open MeasureTheory

namespace LeftToSolve.BSD

private def chord (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => a * chord a b k + b ^ (k + 1)

private def remainder (a b u : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => chord a b (k + 1) + u * remainder a b u k

private theorem chordPositive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 < chord a b k := by
  induction k with
  | zero => simp [chord]
  | succ k ih =>
    change 0 < a * chord a b k + b ^ (k + 1)
    positivity

private theorem chordUpper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    chord a b (k + 1) ≤ (a + b) * chord a b k := by
  have hpow : b ^ k ≤ chord a b k := by
    cases k with
    | zero => simp [chord]
    | succ k =>
      change b ^ (k + 1) ≤ a * chord a b k + b ^ (k + 1)
      exact le_add_of_nonneg_left (mul_nonneg ha.le (chordPositive ha hb k).le)
  have hmul := mul_le_mul_of_nonneg_left hpow hb.le
  rw [← pow_succ'] at hmul
  change a * chord a b k + b ^ (k + 1) ≤ (a + b) * chord a b k
  linarith only [hmul]

private theorem remainderLower {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (k : ℕ) : chord a b k ≤ remainder a b u k := by
  induction k with
  | zero => simp [chord, remainder]
  | succ k ih =>
    change chord a b (k + 1) ≤ chord a b (k + 1) + u * remainder a b u k
    exact le_add_of_nonneg_right (mul_nonneg hu ((chordPositive ha hb k).le.trans ih))

private theorem powerSplit (a b u : ℝ) (k : ℕ) :
    u ^ (k + 2) =
      chord a b (k + 1) * u - a * b * chord a b k + (u - a) * (u - b) * remainder a b u k := by
  induction k with
  | zero => simp only [chord, remainder, pow_one, Nat.zero_add]; ring
  | succ k ih =>
    have recurrence : chord a b (k + 2) =
        (a + b) * chord a b (k + 1) - a * b * chord a b k := by
      simp only [chord, pow_succ]
      ring
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ, ih]
    change _ = chord a b (k + 2) * u - a * b * chord a b (k + 1) +
      (u - a) * (u - b) * (chord a b (k + 1) + u * remainder a b u k)
    rw [recurrence]
    ring

/-- A positive fourth moment and two sign changes force positivity of every
later even moment when the zeroth moment vanishes. -/
theorem positiveHigherMomentsOfTwoSignChanges {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u K : α → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (nonnegativeWeight : ∀ᵐ x ∂μ, 0 ≤ u x)
    (signPattern : ∀ᵐ x ∂μ, 0 ≤ (u x - a) * (u x - b) * K x)
    (momentsIntegrable : ∀ j : ℕ, Integrable (fun x ↦ u x ^ j * K x) μ)
    (zeroMoment : ∫ x, K x ∂μ = 0)
    (positiveFourth : 0 < ∫ x, u x ^ 2 * K x ∂μ) (k : ℕ) :
    0 < ∫ x, u x ^ (k + 2) * K x ∂μ := by
  have h₀ : Integrable K μ := by simpa only [pow_zero, one_mul] using momentsIntegrable 0
  have h₁ : Integrable (fun x ↦ u x * K x) μ := by simpa only [pow_one] using momentsIntegrable 1
  have hk := chordPositive ha hb k
  have hk' := chordPositive ha hb (k + 1)
  by_cases hFirst : 0 < ∫ x, u x * K x ∂μ
  · have hIntegrable := (h₁.const_mul (chord a b (k + 1))).sub
      (h₀.const_mul (a * b * chord a b k))
    have lower : ∀ᵐ x ∂μ, chord a b (k + 1) * (u x * K x) -
        (a * b * chord a b k) * K x ≤ u x ^ (k + 2) * K x := by
      filter_upwards [nonnegativeWeight, signPattern] with x hx hs
      have hQ := hk.le.trans (remainderLower ha hb hx k)
      calc
        _ ≤ _ + ((u x - a) * (u x - b) * K x) * remainder a b (u x) k :=
          le_add_of_nonneg_right (mul_nonneg hs hQ)
        _ = _ := by rw [powerSplit a b (u x) k]; ring
    have bound := integral_mono_ae hIntegrable (momentsIntegrable _) lower
    simp only [Pi.sub_apply] at bound
    rw [integral_sub (h₁.const_mul _) (h₀.const_mul _), integral_const_mul,
      integral_const_mul, zeroMoment, mul_zero, sub_zero] at bound
    exact (mul_pos hk' hFirst).trans_le bound
  · let slope := chord a b (k + 1) - (a + b) * chord a b k
    have hSlope : slope ≤ 0 := sub_nonpos.mpr (chordUpper ha hb k)
    have hIntegrable := ((momentsIntegrable 2).const_mul (chord a b k)).add
      (h₁.const_mul slope)
    have lower : ∀ᵐ x ∂μ, chord a b k * (u x ^ 2 * K x) +
        slope * (u x * K x) ≤ u x ^ (k + 2) * K x := by
      filter_upwards [nonnegativeWeight, signPattern] with x hx hs
      have hQ := sub_nonneg.mpr (remainderLower ha hb hx k)
      calc
        _ ≤ _ + ((u x - a) * (u x - b) * K x) * (remainder a b (u x) k - chord a b k) :=
          le_add_of_nonneg_right (mul_nonneg hs hQ)
        _ = _ := by rw [powerSplit a b (u x) k]; dsimp only [slope]; ring
    have bound := integral_mono_ae hIntegrable (momentsIntegrable _) lower
    simp only [Pi.add_apply] at bound
    rw [integral_add ((momentsIntegrable 2).const_mul _) (h₁.const_mul _),
      integral_const_mul, integral_const_mul] at bound
    exact (add_pos_of_pos_of_nonneg (mul_pos hk positiveFourth)
      (mul_nonneg_of_nonpos_of_nonpos hSlope (le_of_not_gt hFirst))).trans_le bound

private def fourierCoefficient (j : ℕ) : ℤ := a234446Prefix (j + 1)

private def slopeCoefficient (j : ℕ) : ℤ := (j + 1 : ℤ) * a234446Prefix (j + 2)

private def intervalPasses (c : ℕ → ℤ) (terms : ℕ) (sign : Bool) (tail lo hi : ℤ) : Bool :=
  let bounds := roundedHorner 10000000000 lo hi c 0 terms
  if sign then decide (tail < bounds.1) else decide (bounds.2 < -tail)

private def certifiedInterval (c : ℕ → ℤ) (terms : ℕ) (sign : Bool)
    (tail : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, lo, hi => intervalPasses c terms sign tail lo hi
  | d + 1, lo, hi =>
    let mid := (lo + hi) / 2
    intervalPasses c terms sign tail lo hi ||
      (certifiedInterval c terms sign tail d lo mid && certifiedInterval c terms sign tail d mid hi)

private theorem intervalPasses_sound {c : ℕ → ℤ} {terms : ℕ} {sign : Bool}
    {tail lo hi : ℤ} (passes : intervalPasses c terms sign tail lo hi = true)
    {q : ℝ} (hq : 0 ≤ q) (hlo : (lo : ℝ) ≤ 10000000000 * q)
    (hhi : 10000000000 * q ≤ (hi : ℝ)) :
    (tail : ℝ) < if sign then 10000000000 * hornerValue q c 0 terms
      else -(10000000000 * hornerValue q c 0 terms) := by
  have bounds := roundedHorner_sound (s := 10000000000) (by decide) hq hlo hhi c 0 terms
  cases sign with
  | false =>
    have upper : (roundedHorner 10000000000 lo hi c 0 terms).2 < -tail := by
      simpa [intervalPasses] using passes
    have upperReal : ((roundedHorner 10000000000 lo hi c 0 terms).2 : ℝ) < -(tail : ℝ) := by
      exact_mod_cast upper
    have realBound : 10000000000 * hornerValue q c 0 terms ≤
        ((roundedHorner 10000000000 lo hi c 0 terms).2 : ℝ) := by
      simpa only [Int.cast_ofNat] using bounds.2
    simpa only [Bool.false_eq_true, if_false, neg_neg] using neg_lt_neg (realBound.trans_lt upperReal)
  | true =>
    have lower : tail < (roundedHorner 10000000000 lo hi c 0 terms).1 := by
      simpa [intervalPasses] using passes
    have lowerReal : (tail : ℝ) < ((roundedHorner 10000000000 lo hi c 0 terms).1 : ℝ) := by
      exact_mod_cast lower
    simpa using lowerReal.trans_le bounds.1

private theorem certifiedInterval_sound {c : ℕ → ℤ} {terms : ℕ} {sign : Bool}
    {tail lo hi : ℤ} {depth : ℕ}
    (passes : certifiedInterval c terms sign tail depth lo hi = true)
    {q : ℝ} (hq : 0 ≤ q) (hlo : (lo : ℝ) ≤ 10000000000 * q)
    (hhi : 10000000000 * q ≤ (hi : ℝ)) :
    (tail : ℝ) < if sign then 10000000000 * hornerValue q c 0 terms
      else -(10000000000 * hornerValue q c 0 terms) := by
  induction depth generalizing lo hi with
  | zero => exact intervalPasses_sound passes hq hlo hhi
  | succ d ih =>
    simp only [certifiedInterval, Bool.or_eq_true, Bool.and_eq_true] at passes
    rcases passes with direct | ⟨left, right⟩
    · exact intervalPasses_sound direct hq hlo hhi
    · by_cases hmid : 10000000000 * q ≤ (((lo + hi) / 2 : ℤ) : ℝ)
      · exact ih left hlo hmid
      · exact ih right (le_of_not_ge hmid) hhi

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem fourierIntervalComparisons234446 :
    certifiedInterval fourierCoefficient 900 true 1000 8 0 4230000000 = true ∧
    certifiedInterval slopeCoefficient 899 false 1000000 8 4230000000 4250000000 = true ∧
    certifiedInterval fourierCoefficient 900 false 1000 8 4250000000 9420000000 = true ∧
    certifiedInterval slopeCoefficient 899 true 1000000 8 9420000000 9440000000 = true ∧
    certifiedInterval fourierCoefficient 900 true 1000 8 9440000000 9700000000 = true ∧
    certifiedInterval fourierCoefficient 900 true 20000000000 8 9700000000 9875000000 = true := by
  decide +kernel

theorem finiteFourierEnclosures234446 {q : ℝ} (hq : 0 ≤ q) :
    (q ≤ 423 / 1000 → 1000 < 10000000000 * hornerValue q fourierCoefficient 0 900) ∧
    (423 / 1000 ≤ q → q ≤ 425 / 1000 → 1000000 < -(10000000000 * hornerValue q slopeCoefficient 0 899)) ∧
    (425 / 1000 ≤ q → q ≤ 942 / 1000 → 1000 < -(10000000000 * hornerValue q fourierCoefficient 0 900)) ∧
    (942 / 1000 ≤ q → q ≤ 944 / 1000 → 1000000 < 10000000000 * hornerValue q slopeCoefficient 0 899) ∧
    (944 / 1000 ≤ q → q ≤ 97 / 100 → 1000 < 10000000000 * hornerValue q fourierCoefficient 0 900) ∧
    (97 / 100 ≤ q → q ≤ 79 / 80 → 20000000000 < 10000000000 * hornerValue q fourierCoefficient 0 900) := by
  obtain ⟨first, falling, middle, rising, last, fricke⟩ := fourierIntervalComparisons234446
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro upper
    exact certifiedInterval_sound first hq (by push_cast; linarith) (by push_cast; linarith)
  · intro lower upper
    exact certifiedInterval_sound falling hq (by push_cast; linarith) (by push_cast; linarith)
  · intro lower upper
    exact certifiedInterval_sound middle hq (by push_cast; linarith) (by push_cast; linarith)
  · intro lower upper
    exact certifiedInterval_sound rising hq (by push_cast; linarith) (by push_cast; linarith)
  · intro lower upper
    exact certifiedInterval_sound last hq (by push_cast; linarith) (by push_cast; linarith)
  · intro lower upper
    exact certifiedInterval_sound fricke hq (by push_cast; linarith) (by push_cast; linarith)

private def valueTail (q : ℚ) : ℚ :=
  2 * q^900 * (901 / (1 - q) + q / (1 - q)^2)

private def slopeTail (q : ℚ) : ℚ :=
  2 * q^899 * (900 * 901 / (1 - q) + 1801 * q / (1 - q)^2 + q * (1 + q) / (1 - q)^3)

theorem fourierTailComparisons234446 :
    valueTail (97 / 100) < 1 / 10000000 ∧ valueTail (79 / 80) < 2 ∧
      slopeTail (944 / 1000) < 1 / 10000 := by
  decide +kernel

#print axioms positiveHigherMomentsOfTwoSignChanges
#print axioms fourierIntervalComparisons234446
#print axioms finiteFourierEnclosures234446
#print axioms fourierTailComparisons234446

end LeftToSolve.BSD
