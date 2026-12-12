import OMAStatements.S_mo_425917
import Mathlib

-- Reduction mo-425917.R2 of Is the Beta distribution decomposable?
-- Credit: @alinamuliak
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MathOverflow 425917 to a statement about finitely many polynomial coefficients

Notation: `(a)_k` is the rising factorial `(ascPochhammer ℝ k).eval a`, and
`P_N(z) = ∑_{k ≤ N} C(N,k) (α)_k (β)_{N-k} z^k`, a positive multiple of the probability generating
function of the beta-binomial law `BB(N; α, β)`.

## The hypotheses

Both say: for infinitely many `N`, `P_N = A * B` with real polynomials `A`, `B` that have
nonnegative coefficients and degrees at most `2N/3`.

* `H1`: the symmetric case `α = β ≥ 1`.
* `H2`: the case `1 ≤ α < β`.

They are open. They are the finite form of the positivity question behind the problem, so this file
does not make the problem easier in substance; it removes all analysis from what is left to prove.
Numerically the factorisation that splits the zeros of `P_N` alternately by argument (odd `N`) has
nonnegative coefficients and degrees `(N-1)/2`, `(N+1)/2` in every case tried: 18 parameter pairs
with `1 ≤ α ≤ β ≤ 300` at `N = 5, 11, 21, 31`, and 8 of them at `N = 41, 61, 101`. That is evidence,
not a proof. For `α = β = 1` and `N + 1 = 2m` one can take `A = 1 + z + ... + z^(m-1)` and
`B = N! (1 + z^m)`.

## What is proved here

`main : H1 → H2 →` the target. Steps:

1. `bb_sum_eq_integral`: `P_N(z) = (α+β)_N ∫ (1 - x + x z)^N dBeta(α,β)(x)` for complex `z`
   (binomial theorem and the Beta moments, `integral_pow_mul_pow_betaMeasure`).
2. `bb_tendsto`: at `z = exp (i t / N)` the integral tends to the characteristic function of
   `Beta(α, β)` at `t` (dominated convergence).
3. `exists_probabilityMeasure_of_poly`: a polynomial `Q` with nonnegative coefficients, `Q(1) > 0`
   and `3 deg Q ≤ 2N` gives the probability measure `∑ (q_k / Q(1)) δ_(k/N)` on `[0, 2/3]`, whose
   characteristic function at `t` is `Q(exp (i t / N)) / Q(1)`.
4. `exists_limit_factors`: `ProbabilityMeasure (Icc 0 (2/3))` is compact, so along an ultrafilter
   both sequences of factor measures converge weakly; the product of the two limiting
   characteristic functions is the characteristic function of `Beta(α, β)`.
5. `decomposable_of_limit_factors`: push the limits forward to `ℝ`; `Measure.ext_of_charFun` and
   `charFun_conv` give `ν₁ ∗ ν₂ = Beta(α, β)`. Neither factor is a Dirac mass, because both live on
   `[0, 2/3]` while `Beta(α, β)` charges every subinterval of `[0, 1]`
   (`ne_dirac_of_conv_eq_beta`).
6. The case `α > β` follows by the reflection `x ↦ 1 - x` (`decomposable_symm`, copied with its
   dependencies from the merged reduction R1 of this problem).
-/

namespace OMA.R_mo_425917_R2

open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped ENNReal BigOperators

/-- Symmetric case `α = β = a ≥ 1`: for infinitely many `N` the polynomial
`∑_{k ≤ N} C(N,k) (a)_k (a)_{N-k} X^k` is a product of two real polynomials with nonnegative
coefficients, each of degree at most `2N/3`. -/
def H1 : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A B : Polynomial ℝ,
    (∀ k : ℕ, 0 ≤ A.coeff k) ∧ (∀ k : ℕ, 0 ≤ B.coeff k) ∧
    3 * A.natDegree ≤ 2 * N ∧ 3 * B.natDegree ≤ 2 * N ∧
    A * B = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((N.choose k : ℝ) * (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ (N - k)).eval a) * Polynomial.X ^ k

/-- Case `1 ≤ a < b`: for infinitely many `N` the polynomial
`∑_{k ≤ N} C(N,k) (a)_k (b)_{N-k} X^k` is a product of two real polynomials with nonnegative
coefficients, each of degree at most `2N/3`. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a < b → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A B : Polynomial ℝ,
    (∀ k : ℕ, 0 ≤ A.coeff k) ∧ (∀ k : ℕ, 0 ≤ B.coeff k) ∧
    3 * A.natDegree ≤ 2 * N ∧ 3 * B.natDegree ≤ 2 * N ∧
    A * B = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((N.choose k : ℝ) * (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ (N - k)).eval b) * Polynomial.X ^ k

/-- `Γ(a + n) = (a)_n Γ(a)` for `a > 0`. -/
lemma gamma_add_nat (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a + ((n + 1 : ℕ) : ℝ) = (a + n) + 1 := by push_cast; ring
    have hne : a + (n : ℝ) ≠ 0 := by positivity
    rw [h, Real.Gamma_add_one hne, ih, ascPochhammer_succ_eval]
    ring

lemma betaPDFReal_nonneg_of_pos (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ betaPDFReal a b x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · rw [betaPDFReal, if_neg hx]

lemma betaPDF_toReal (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (betaPDF a b x).toReal = betaPDFReal a b x := by
  rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg_of_pos a b x ha hb)]

/-- Integrals against `Beta(a, b)` as Lebesgue integrals against its density. -/
lemma integral_betaMeasure_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(betaMeasure a b) = ∫ x, betaPDFReal a b x * g x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · congr 1 with x
    rw [betaPDF_toReal a b x ha hb, smul_eq_mul]
  · exact (measurable_betaPDFReal a b).ennreal_ofReal
  · exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)

lemma integral_betaPDFReal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have hp : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h := integral_betaMeasure_eq a b ha hb (fun _ => (1 : ℝ))
  simpa using h.symm

/-- Beta moments: `∫ x^k (1-x)^m dBeta(a,b) = (a)_k (b)_m / (a+b)_(k+m)`. -/
lemma integral_pow_mul_pow_betaMeasure (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k m : ℕ) :
    ∫ x, x ^ k * (1 - x) ^ m ∂(betaMeasure a b) =
      (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ m).eval b /
        (ascPochhammer ℝ (k + m)).eval (a + b) := by
  have hak : 0 < a + k := by positivity
  have hbm : 0 < b + m := by positivity
  rw [integral_betaMeasure_eq a b ha hb]
  have hpt : ∀ x : ℝ, betaPDFReal a b x * (x ^ k * (1 - x) ^ m) =
      (beta (a + k) (b + m) / beta a b) * betaPDFReal (a + k) (b + m) x := by
    intro x
    by_cases hx : 0 < x ∧ x < 1
    · have h1x : 0 < 1 - x := by linarith [hx.2]
      rw [betaPDFReal, betaPDFReal, if_pos hx, if_pos hx]
      have e1 : x ^ (a + k - 1) = x ^ (a - 1) * x ^ k := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_add hx.1]
        congr 1
        ring
      have e2 : (1 - x) ^ (b + m - 1) = (1 - x) ^ (b - 1) * (1 - x) ^ m := by
        rw [← Real.rpow_natCast (1 - x) m, ← Real.rpow_add h1x]
        congr 1
        ring
      rw [e1, e2]
      have hB1 : beta a b ≠ 0 := (beta_pos ha hb).ne'
      have hB2 : beta (a + k) (b + m) ≠ 0 := (beta_pos hak hbm).ne'
      field_simp
    · rw [betaPDFReal, betaPDFReal, if_neg hx, if_neg hx]
      ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_betaPDFReal _ _ hak hbm, mul_one]
  rw [beta, beta]
  have hG : a + k + (b + m) = (a + b) + ((k + m : ℕ) : ℝ) := by push_cast; ring
  rw [hG, gamma_add_nat a ha k, gamma_add_nat b hb m,
    gamma_add_nat (a + b) (add_pos ha hb) (k + m)]
  have hΓa := (Real.Gamma_pos_of_pos ha).ne'
  have hΓb := (Real.Gamma_pos_of_pos hb).ne'
  have hΓab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hP := (ascPochhammer_pos (k + m) (a + b) (add_pos ha hb)).ne'
  field_simp

/-- `Beta(a, b)` is carried by the open unit interval. -/
lemma ae_mem_Ioo_betaMeasure (a b : ℝ) :
    ∀ᵐ x ∂(betaMeasure a b), x ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, ae_withDensity_iff hm]
  refine ae_of_all _ (fun x hx => ?_)
  by_contra hmem
  apply hx
  rcases le_or_gt x 0 with h | h
  · exact betaPDF_eq_zero_of_nonpos h
  · exact betaPDF_eq_zero_of_one_le (not_lt.mp (fun hlt => hmem ⟨h, hlt⟩))

/-- The beta-binomial generating polynomial as a Beta mixture of binomial ones. -/
lemma bb_sum_eq_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (N + 1),
      (((N.choose k : ℝ) * (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ (N - k)).eval b : ℝ) : ℂ) * z ^ k =
    (((ascPochhammer ℝ N).eval (a + b) : ℝ) : ℂ) *
      ∫ x : ℝ, (1 - (x : ℂ) + (x : ℂ) * z) ^ N ∂(betaMeasure a b) := by
  have hp : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hint : ∀ k m : ℕ,
      Integrable (fun x : ℝ => ((x ^ k * (1 - x) ^ m : ℝ) : ℂ)) (betaMeasure a b) := by
    intro k m
    have hc : Continuous fun x : ℝ => ((x ^ k * (1 - x) ^ m : ℝ) : ℂ) := by fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le k) (pow_nonneg h1x m))]
    exact mul_le_one₀ (pow_le_one₀ hx.1.le hx.2.le) (pow_nonneg h1x m)
      (pow_le_one₀ h1x (by linarith [hx.1]))
  have hexp : ∀ x : ℝ, (1 - (x : ℂ) + (x : ℂ) * z) ^ N =
      ∑ k ∈ Finset.range (N + 1),
        ((x ^ k * (1 - x) ^ (N - k) : ℝ) : ℂ) * ((N.choose k : ℂ) * z ^ k) := by
    intro x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun k _ => (hint k (N - k)).mul_const _), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkN : k + (N - k) = N := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP : (ascPochhammer ℝ N).eval (a + b) ≠ 0 :=
    (ascPochhammer_pos N (a + b) (add_pos ha hb)).ne'
  have hPc : (((ascPochhammer ℝ N).eval (a + b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  rw [integral_mul_const, integral_complex_ofReal, integral_pow_mul_pow_betaMeasure a b ha hb k (N - k), hkN]
  push_cast
  field_simp

/-- The beta-binomial law divided by `N` converges to `Beta(a, b)`: characteristic functions. -/
lemma bb_tendsto (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ,
        (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / (N : ℂ) * I)) ^ N ∂(betaMeasure a b))
      atTop (𝓝 (charFun (betaMeasure a b) t)) := by
  have hp : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  rw [charFun_apply_real]
  have hc : Tendsto (fun N : ℕ => (N : ℂ) * (Complex.exp ((t : ℂ) / (N : ℂ) * I) - 1)) atTop
      (𝓝 ((t : ℂ) * I)) := by
    have hd : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * ((t : ℂ) * I))) ((t : ℂ) * I) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ((t : ℂ) * I)) ((t : ℂ) * I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const ((t : ℂ) * I)
      simpa using h1.cexp
    have hs := hd.tendsto_slope_zero_right
    have hN : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    have h2 := hs.comp hN
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN0
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      inv_inv, Complex.real_smul]
    push_cast
    congr 3
    field_simp
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro N
    have hcont : Continuous fun x : ℝ =>
        (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / (N : ℂ) * I)) ^ N := by fun_prop
    exact hcont.aestronglyMeasurable
  · intro N
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    have hw : ‖Complex.exp ((t : ℂ) / (N : ℂ) * I)‖ = 1 := by
      have e : (t : ℂ) / (N : ℂ) * I = ((t / N : ℝ) : ℂ) * I := by push_cast; ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    calc ‖1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / (N : ℂ) * I)‖
        ≤ ‖1 - (x : ℂ)‖ + ‖(x : ℂ) * Complex.exp ((t : ℂ) / (N : ℂ) * I)‖ := norm_add_le _ _
      _ = (1 - x) + x := by
          rw [norm_mul, hw, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2]),
            Real.norm_of_nonneg hx.1.le]
      _ = 1 := by ring
  · refine ae_of_all _ (fun x => ?_)
    have hg : Tendsto (fun N : ℕ =>
        (N : ℂ) * ((x : ℂ) * (Complex.exp ((t : ℂ) / (N : ℂ) * I) - 1))) atTop
        (𝓝 ((x : ℂ) * ((t : ℂ) * I))) := by
      refine (hc.const_mul (x : ℂ)).congr (fun N => ?_)
      ring
    have h := Complex.tendsto_one_add_pow_exp_of_tendsto hg
    have e : Complex.exp ((x : ℂ) * ((t : ℂ) * I)) = Complex.exp ((t : ℂ) * (x : ℂ) * I) := by
      ring_nf
    rw [e] at h
    refine h.congr (fun N => ?_)
    ring

/-- A polynomial with nonnegative coefficients as a probability measure on `[0, 2/3]`
with atoms at the points `k / N`. -/
lemma exists_probabilityMeasure_of_poly (Q : Polynomial ℝ) (hQ : ∀ k : ℕ, 0 ≤ Q.coeff k)
    (hQ1 : 0 < Q.eval 1) (N : ℕ) (hN : 0 < N) (hdeg : 3 * Q.natDegree ≤ 2 * N) :
    ∃ μ : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3)), ∀ t : ℝ,
      ∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(μ : Measure (Icc (0 : ℝ) (2 / 3))) =
        Polynomial.aeval (Complex.exp ((t : ℂ) / (N : ℂ) * I)) Q / ((Q.eval 1 : ℝ) : ℂ) := by
  have h01 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hw0 : ∀ k : ℕ, 0 ≤ Q.coeff k / Q.eval 1 := fun k => div_nonneg (hQ k) hQ1.le
  have hsum : ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k / Q.eval 1 = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hQ1.ne', Polynomial.eval_eq_sum_range]
    simp
  have hprob : IsProbabilityMeasure
      (∑ k ∈ Finset.range (Q.natDegree + 1), ENNReal.ofReal (Q.coeff k / Q.eval 1) •
        Measure.dirac (Set.projIcc (0 : ℝ) (2 / 3) h01 ((k : ℝ) / N))) := by
    constructor
    simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw0 k), hsum, ENNReal.ofReal_one]
  refine ⟨⟨_, hprob⟩, fun t => ?_⟩
  have hcont : Continuous fun x : Icc (0 : ℝ) (2 / 3) =>
      Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I) := by fun_prop
  have hbound : ∀ x : Icc (0 : ℝ) (2 / 3), ‖Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)‖ ≤ 1 := by
    intro x
    have e : (t : ℂ) * ((x : ℝ) : ℂ) * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hint : ∀ k ∈ Finset.range (Q.natDegree + 1),
      Integrable (fun x : Icc (0 : ℝ) (2 / 3) => Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I))
        (ENNReal.ofReal (Q.coeff k / Q.eval 1) •
          Measure.dirac (Set.projIcc (0 : ℝ) (2 / 3) h01 ((k : ℝ) / N))) := by
    intro k _
    exact (Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ hbound)).smul_measure
      ENNReal.ofReal_ne_top
  rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure hint, Polynomial.aeval_eq_sum_range,
    Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ((k : ℝ) / N) ∈ Icc (0 : ℝ) (2 / 3) := by
    constructor
    · positivity
    · rw [div_le_iff₀ hNpos]
      have h3 : (3 : ℝ) * k ≤ 2 * N := by
        exact_mod_cast (le_trans (Nat.mul_le_mul_left 3 hk') hdeg)
      linarith
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 k),
    Set.projIcc_of_mem h01 hmem]
  have hexp : Complex.exp ((t : ℂ) * (((k : ℝ) / N : ℝ) : ℂ) * I) =
      Complex.exp ((t : ℂ) / (N : ℂ) * I) ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- Compactness step: weak limits of the two sequences of factor measures along an ultrafilter. -/
lemma exists_limit_factors {a b : ℝ}
    (μA μB : ℕ → ProbabilityMeasure (Icc (0 : ℝ) (2 / 3))) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hprod : ∀ (M : ℕ) (t : ℝ),
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(μA M : Measure (Icc (0 : ℝ) (2 / 3)))) *
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(μB M : Measure (Icc (0 : ℝ) (2 / 3)))) =
      ∫ x : ℝ, (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I)) ^ (n M)
          ∂(betaMeasure a b))
    (hlim : ∀ t : ℝ, Tendsto (fun N : ℕ => ∫ x : ℝ,
        (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / (N : ℂ) * I)) ^ N ∂(betaMeasure a b))
      atTop (𝓝 (charFun (betaMeasure a b) t))) :
    ∃ νA νB : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3)), ∀ t : ℝ,
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(νA : Measure (Icc (0 : ℝ) (2 / 3)))) *
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(νB : Measure (Icc (0 : ℝ) (2 / 3)))) =
      charFun (betaMeasure a b) t := by
  have hU : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hA : Tendsto μA ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 ((Ultrafilter.of atTop : Ultrafilter ℕ).map μA).lim) :=
    ((Ultrafilter.of atTop : Ultrafilter ℕ).map μA).le_nhds_lim
  have hB : Tendsto μB ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 ((Ultrafilter.of atTop : Ultrafilter ℕ).map μB).lim) :=
    ((Ultrafilter.of atTop : Ultrafilter ℕ).map μB).le_nhds_lim
  refine ⟨((Ultrafilter.of atTop : Ultrafilter ℕ).map μA).lim,
    ((Ultrafilter.of atTop : Ultrafilter ℕ).map μB).lim, fun t => ?_⟩
  have hcont : Continuous fun x : Icc (0 : ℝ) (2 / 3) =>
      Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I) := by fun_prop
  have hfA := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hA
    (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)
  have hfB := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hB
    (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)
  have h2 : Tendsto (fun M : ℕ => ∫ x : ℝ,
      (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I)) ^ (n M)
        ∂(betaMeasure a b))
      ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) (𝓝 (charFun (betaMeasure a b) t)) :=
    ((hlim t).comp hn).mono_left hU
  have h3 := h2.congr (fun M => (hprod M t).symm)
  exact tendsto_nhds_unique (hfA.mul hfB) h3

/-- `Beta(a, b)` charges every subinterval of `[0, 1]`. -/
lemma betaMeasure_Ioo_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) : 0 < betaMeasure a b (Ioo u v) := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo, lintegral_pos_iff_support hm]
  have hsub : Ioo u v ⊆ Function.support (betaPDF a b) := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hu hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hv
    rw [Function.mem_support, betaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact betaPDFReal_pos hx0 hx1 ha hb
  calc (0 : ℝ≥0∞) < volume (Ioo u v) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
    _ = (volume.restrict (Ioo u v)) (Ioo u v) := by rw [Measure.restrict_apply_self]
    _ ≤ (volume.restrict (Ioo u v)) (Function.support (betaPDF a b)) := measure_mono hsub

/-- If `ν₁ ∗ ν₂ = Beta(a, b)` and `ν₂` lives on `[0, 2/3]`, then `ν₁` is not a Dirac mass. -/
lemma ne_dirac_of_conv_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₂] (h2 : ν₂ (Icc (0 : ℝ) (2 / 3))ᶜ = 0)
    (hconv : ν₁.conv ν₂ = betaMeasure a b) (c : ℝ) : ν₁ ≠ Measure.dirac c := by
  intro h
  rw [h, Measure.dirac_conv] at hconv
  have hmeas : Measurable (fun y : ℝ => c + y) := measurable_const_add c
  have hlow : betaMeasure a b (Iio c) = 0 := by
    rw [← hconv, Measure.map_apply hmeas measurableSet_Iio]
    refine measure_mono_null ?_ h2
    intro y hy
    simp only [mem_preimage, mem_Iio] at hy
    simp only [mem_compl_iff, mem_Icc, not_and, not_le]
    intro h0
    linarith
  have hhigh : betaMeasure a b (Ioi (c + 2 / 3)) = 0 := by
    rw [← hconv, Measure.map_apply hmeas measurableSet_Ioi]
    refine measure_mono_null ?_ h2
    intro y hy
    simp only [mem_preimage, mem_Ioi] at hy
    simp only [mem_compl_iff, mem_Icc, not_and, not_le]
    intro _
    linarith
  have hc : c ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have hpos := betaMeasure_Ioo_pos ha hb (le_refl (0 : ℝ)) (lt_min hc one_pos) (min_le_right c 1)
    have hsub : Ioo (0 : ℝ) (min c 1) ⊆ Iio c := fun y hy => lt_of_lt_of_le hy.2 (min_le_left c 1)
    exact hpos.ne' (measure_mono_null hsub hlow)
  have hpos := betaMeasure_Ioo_pos ha hb (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) (le_refl 1)
  have hsub : Ioo (2 / 3 : ℝ) 1 ⊆ Ioi (c + 2 / 3) := by
    intro y hy
    simp only [mem_Ioi]
    linarith [hy.1]
  exact hpos.ne' (measure_mono_null hsub hhigh)

/-- From two laws on `[0, 2/3]` whose characteristic functions multiply to that of `Beta(a, b)`
to a decomposition on the real line. -/
lemma decomposable_of_limit_factors {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (νA νB : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3)))
    (h : ∀ t : ℝ,
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(νA : Measure (Icc (0 : ℝ) (2 / 3)))) *
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(νB : Measure (Icc (0 : ℝ) (2 / 3)))) =
      charFun (betaMeasure a b) t) :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure a b := by
  have hp : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hval : Measurable (Subtype.val : Icc (0 : ℝ) (2 / 3) → ℝ) := measurable_subtype_coe
  have hP : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3)),
      IsProbabilityMeasure ((ν : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val) :=
    fun ν => Measure.isProbabilityMeasure_map hval.aemeasurable
  have hP1 := hP νA
  have hP2 := hP νB
  have hcf : ∀ (ν : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3))) (t : ℝ),
      charFun ((ν : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val) t =
        ∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(ν : Measure (Icc (0 : ℝ) (2 / 3))) := by
    intro ν t
    have hc : Continuous fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * I) := by fun_prop
    rw [charFun_apply_real, integral_map hval.aemeasurable hc.aestronglyMeasurable]
  have hsupp : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) (2 / 3)),
      ((ν : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val) (Icc (0 : ℝ) (2 / 3))ᶜ = 0 := by
    intro ν
    rw [Measure.map_apply hval measurableSet_Icc.compl]
    have hempty : (Subtype.val : Icc (0 : ℝ) (2 / 3) → ℝ) ⁻¹' (Icc (0 : ℝ) (2 / 3))ᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact x.2
    rw [hempty, measure_empty]
  have hconv : ((νA : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val).conv
      ((νB : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val) = betaMeasure a b := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, hcf νA t, hcf νB t, h t]
  have hconv' : ((νB : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val).conv
      ((νA : Measure (Icc (0 : ℝ) (2 / 3))).map Subtype.val) = betaMeasure a b := by
    rw [Measure.conv_comm]
    exact hconv
  exact ⟨_, _, hP1, hP2, fun c => ne_dirac_of_conv_eq_beta ha hb (hsupp νB) hconv c,
    fun c => ne_dirac_of_conv_eq_beta ha hb (hsupp νA) hconv' c, hconv⟩

/-- The finite statement for `(a, b)` implies that `Beta(a, b)` is decomposable. -/
lemma decomposable_of_fin {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A B : Polynomial ℝ,
      (∀ k : ℕ, 0 ≤ A.coeff k) ∧ (∀ k : ℕ, 0 ≤ B.coeff k) ∧
      3 * A.natDegree ≤ 2 * N ∧ 3 * B.natDegree ≤ 2 * N ∧
      A * B = ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((N.choose k : ℝ) * (ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ (N - k)).eval b) * Polynomial.X ^ k) :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure a b := by
  have hp : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  choose n hn A B hA hB hdA hdB hAB using fun M : ℕ => h (M + 1)
  have hnpos : ∀ M, 0 < n M := fun M => lt_of_lt_of_le (Nat.succ_pos M) (hn M)
  have hPpos : ∀ M, 0 < (ascPochhammer ℝ (n M)).eval (a + b) :=
    fun M => ascPochhammer_pos _ _ (add_pos ha hb)
  have hP1 : ∀ M, (A M).eval 1 * (B M).eval 1 = (ascPochhammer ℝ (n M)).eval (a + b) := by
    intro M
    have h1 := bb_sum_eq_integral a b ha hb (n M) 1
    simp only [one_pow, mul_one, sub_add_cancel, integral_const, probReal_univ, one_smul] at h1
    rw [← Polynomial.eval_mul, hAB M, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    exact_mod_cast h1
  have hev_nonneg : ∀ Q : Polynomial ℝ, (∀ k : ℕ, 0 ≤ Q.coeff k) → 0 ≤ Q.eval 1 := by
    intro Q hQ
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg (fun k _ => by simpa using hQ k)
  have hA1 : ∀ M, 0 < (A M).eval 1 := by
    intro M
    rcases (hev_nonneg (A M) (hA M)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h3 := hP1 M
      rw [← h0, zero_mul] at h3
      exact (hPpos M).ne h3
  have hB1 : ∀ M, 0 < (B M).eval 1 := by
    intro M
    rcases (hev_nonneg (B M) (hB M)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h3 := hP1 M
      rw [← h0, mul_zero] at h3
      exact (hPpos M).ne h3
  choose μA hμA using fun M =>
    exists_probabilityMeasure_of_poly (A M) (hA M) (hA1 M) (n M) (hnpos M) (hdA M)
  choose μB hμB using fun M =>
    exists_probabilityMeasure_of_poly (B M) (hB M) (hB1 M) (n M) (hnpos M) (hdB M)
  have hntend : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun M => (Nat.le_succ M).trans (hn M)) tendsto_id
  have hprod : ∀ (M : ℕ) (t : ℝ),
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(μA M : Measure (Icc (0 : ℝ) (2 / 3)))) *
      (∫ x : Icc (0 : ℝ) (2 / 3), Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * I)
          ∂(μB M : Measure (Icc (0 : ℝ) (2 / 3)))) =
      ∫ x : ℝ, (1 - (x : ℂ) + (x : ℂ) * Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I)) ^ (n M)
          ∂(betaMeasure a b) := by
    intro M t
    have hz := bb_sum_eq_integral a b ha hb (n M) (Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I))
    have hmul : Polynomial.aeval (Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I)) (A M) *
        Polynomial.aeval (Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I)) (B M) =
        ∑ k ∈ Finset.range (n M + 1),
          ((((n M).choose k : ℝ) * (ascPochhammer ℝ k).eval a *
            (ascPochhammer ℝ (n M - k)).eval b : ℝ) : ℂ) *
              Complex.exp ((t : ℂ) / ((n M : ℕ) : ℂ) * I) ^ k := by
      rw [← map_mul, hAB M, map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rfl
    have hPc : (((ascPochhammer ℝ (n M)).eval (a + b) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hPpos M).ne'
    rw [hμA M t, hμB M t, div_mul_div_comm, hmul, hz, ← Complex.ofReal_mul, hP1 M]
    exact mul_div_cancel_left₀ _ hPc
  obtain ⟨νA, νB, hν⟩ := exists_limit_factors μA μB n hntend hprod (bb_tendsto a b ha hb)
  exact decomposable_of_limit_factors ha hb νA νB hν

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/343f8aaeeb4fe2298b43c376de5eaef74ce9f140/reductions/mo-425917.R1.lean#L131-L132 (via LTS Wiki)
lemma beta_comm (α β : ℝ) : beta α β = beta β α := by
  simp only [beta, mul_comm, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/343f8aaeeb4fe2298b43c376de5eaef74ce9f140/reductions/mo-425917.R1.lean#L134-L146 (via LTS Wiki)
lemma betaPDFReal_symm (α β x : ℝ) :
    betaPDFReal α β (1 - x) = betaPDFReal β α x := by
  simp only [betaPDFReal, beta_comm α β]
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [if_pos hx', if_pos hx]
    have hsub : 1 - (1 - x) = x := by ring
    rw [hsub]
    ring
  · have hx' : ¬ (0 < 1 - x ∧ 1 - x < 1) := by
      intro h
      exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [if_neg hx', if_neg hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/343f8aaeeb4fe2298b43c376de5eaef74ce9f140/reductions/mo-425917.R1.lean#L148-L178 (via LTS Wiki)
lemma charFun_betaMeasure (α β t : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    charFun (betaMeasure α β) t =
      ∫ x in (0 : ℝ)..1, (betaPDFReal α β x : ℂ) * Complex.exp ((t * x : ℝ) * I) := by
  rw [charFun_apply_real, betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · have h_eq :
        (fun x : ℝ => (betaPDF α β x).toReal • Complex.exp (↑t * ↑x * I)) =
          Set.indicator (Ioo 0 1)
            (fun x : ℝ => (betaPDFReal α β x : ℂ) * Complex.exp ((t * x : ℝ) * I)) := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hmem : 0 < x ∧ x < 1 := ⟨hx.1, hx.2⟩
        have hpos : 0 ≤ (1 / beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
          have hp := betaPDFReal_pos hx.1 hx.2 hα hβ
          rw [betaPDFReal, if_pos hmem] at hp
          exact hp.le
        rw [Set.indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2,
          ENNReal.toReal_ofReal hpos, betaPDFReal, if_pos hmem, Complex.real_smul]
        push_cast
        rfl
      · rw [Set.indicator_of_notMem hx]
        have hzero : betaPDF α β x = 0 := by
          rcases le_or_gt x 0 with hle | hgt
          · exact betaPDF_eq_zero_of_nonpos hle
          · have hge : 1 ≤ x := not_lt.mp (fun hlt => hx ⟨hgt, hlt⟩)
            exact betaPDF_eq_zero_of_one_le hge
        simp [hzero]
    rw [h_eq, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  · exact (measurable_betaPDFReal α β).ennreal_ofReal
  · exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/343f8aaeeb4fe2298b43c376de5eaef74ce9f140/reductions/mo-425917.R1.lean#L180-L225 (via LTS Wiki)
lemma betaMeasure_map_one_sub (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (betaMeasure α β).map (fun x : ℝ => 1 - x) = betaMeasure β α := by
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have : IsProbabilityMeasure (betaMeasure β α) := isProbabilityMeasureBeta hβ hα
  have : IsProbabilityMeasure ((betaMeasure α β).map (fun x : ℝ => 1 - x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hrew :
      (∫ x, Complex.exp (↑t * ↑(1 - x) * I) ∂betaMeasure α β) =
        Complex.exp (↑t * I) * charFun (betaMeasure α β) (-t) := by
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1 with x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, charFun_betaMeasure α β (-t) hα hβ, charFun_betaMeasure β α t hβ hα,
    ← intervalIntegral.integral_const_mul]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (betaPDFReal α β u : ℂ) * Complex.exp ((t * (1 - u) : ℝ) * I))
      (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  have h0 : (1 : ℝ) - 1 = 0 := by norm_num
  have h1 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [h0, h1] at hcomp
  have hlhs :
      (∫ x in (0 : ℝ)..1,
        Complex.exp (↑t * I) * ((betaPDFReal α β x : ℂ) * Complex.exp ((-t * x : ℝ) * I))) =
      ∫ x in (0 : ℝ)..1,
        (betaPDFReal α β x : ℂ) * Complex.exp ((t * (1 - x) : ℝ) * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlhs, ← hcomp]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [betaPDFReal_symm α β x]
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/343f8aaeeb4fe2298b43c376de5eaef74ce9f140/reductions/mo-425917.R1.lean#L227-L287 (via LTS Wiki)
lemma decomposable_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure α β) :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure β α := by
  rcases h with ⟨ν₁, ν₂, hP₁, hP₂, hnd₁, hnd₂, hconv⟩
  refine ⟨ν₁.map (fun x : ℝ => -x), ν₂.map (fun x : ℝ => 1 - x),
    Measure.isProbabilityMeasure_map (by fun_prop),
    Measure.isProbabilityMeasure_map (by fun_prop), ?_, ?_, ?_⟩
  · intro c hc
    apply hnd₁ (-c)
    have hmap := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => -x)) hc
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_dirac c] at hmap
    have hid : ((fun x : ℝ => -x) ∘ (fun x : ℝ => -x)) = id := by
      ext x; simp
    rw [hid, Measure.map_id] at hmap
    exact hmap
  · intro c hc
    apply hnd₂ (1 - c)
    have hmap := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => 1 - x)) hc
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_dirac c] at hmap
    have hid : ((fun x : ℝ => 1 - x) ∘ (fun x : ℝ => 1 - x)) = id := by
      ext x; simp only [Function.comp_apply, id_eq]; ring
    rw [hid, Measure.map_id] at hmap
    exact hmap
  · have : IsProbabilityMeasure (ν₁.map (fun x : ℝ => -x)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have : IsProbabilityMeasure (ν₂.map (fun x : ℝ => 1 - x)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have : IsProbabilityMeasure (betaMeasure β α) := isProbabilityMeasureBeta hβ hα
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, ← betaMeasure_map_one_sub α β hα hβ, ← hconv]
    have h1 : charFun (ν₁.map (fun x : ℝ => -x)) t = charFun ν₁ (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
      congr 1 with x
      congr 1
      push_cast
      ring
    have h2 : charFun (ν₂.map (fun x : ℝ => 1 - x)) t =
        Complex.exp (↑t * I) * charFun ν₂ (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
        charFun_apply_real, ← integral_const_mul]
      congr 1 with x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : charFun ((ν₁.conv ν₂).map (fun x : ℝ => 1 - x)) t =
        Complex.exp (↑t * I) * charFun (ν₁.conv ν₂) (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
        charFun_apply_real, ← integral_const_mul]
      congr 1 with x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3, charFun_conv]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_425917.main := by
  intro h1 h2 α β hα hβ
  rcases lt_trichotomy α β with h | h | h
  · exact decomposable_of_fin (by linarith) (by linarith) (h2 α β hα h)
  · subst h
    exact decomposable_of_fin (by linarith) (by linarith) (h1 α hα)
  · exact decomposable_symm (by linarith) (by linarith)
      (decomposable_of_fin (by linarith) (by linarith) (h2 β α hβ h))

end OMA.R_mo_425917_R2
