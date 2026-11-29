import OMAStatements.S_oeis_a275322
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Proof of OEIS A275322

We prove that the infinite product
  (1/3) * (5/3) * (5/7) * (9/7) * (9/11) * (13/11) * ...
converges to `agm(1, sqrt 2)^2 / pi`.

The proof proceeds in three steps:
1. Pairing consecutive factors and applying Euler's limit formula for `Real.Gamma`
   (`Real.GammaSeq_tendsto_Gamma`), we show that the partial products converge to
   `4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2`.
2. Using Gauss's AGM invariance for the elliptic integral
   `I(a, b) = integral_{0}^{pi/2} d theta / sqrt(a^2 cos^2 theta + b^2 sin^2 theta)`
   via the substitutions `t = b tan theta` and `u = (t - a b / t) / 2`, we show that
   `I(1, sqrt 2) = pi / (2 * agm(1, sqrt 2))`.
3. Substituting `t = sin theta` and `u = t^4` expresses `4 * I(1, sqrt 2)` as the
   Beta integral `B(1/4, 1/2) = Real.Gamma (1/4) * sqrt pi / Real.Gamma (3/4)`,
   yielding `agm(1, sqrt 2)^2 / pi = 4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2`.
-/

namespace OMA.P_oeis_a275322

open Filter Topology MeasureTheory Set Real
open scoped Nat NNReal

/-! ### Step 1: The infinite product via Euler's Gamma limit -/

private lemma factor_two_mul (m : ℕ) :
    OMA.S_oeis_a275322.factor (2 * m) = (4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 3) := by
  unfold OMA.S_oeis_a275322.factor
  have hmod : (2 * (2 * m) + 1) % 4 = 1 := by omega
  rw [if_pos hmod]
  push_cast
  ring

private lemma factor_two_mul_add_one (m : ℕ) :
    OMA.S_oeis_a275322.factor (2 * m + 1) = (4 * (m : ℝ) + 5) / (4 * (m : ℝ) + 3) := by
  unfold OMA.S_oeis_a275322.factor
  have hmod : (2 * (2 * m + 1) + 1) % 4 ≠ 1 := by omega
  rw [if_neg hmod]
  push_cast
  ring

private lemma factor_pair (m : ℕ) :
    OMA.S_oeis_a275322.factor (2 * m) * OMA.S_oeis_a275322.factor (2 * m + 1) =
      ((1 / 4 : ℝ) + m) * ((5 / 4 : ℝ) + m) / (((3 / 4 : ℝ) + m) ^ 2) := by
  rw [factor_two_mul, factor_two_mul_add_one]
  have h1 : (4 * (m : ℝ) + 3) ≠ 0 := by positivity
  have h2 : ((3 / 4 : ℝ) + m) ≠ 0 := by positivity
  field_simp
  ring

private lemma prod_range_two_mul (N : ℕ) :
    ∏ k ∈ Finset.range (2 * N), OMA.S_oeis_a275322.factor k =
      ∏ m ∈ Finset.range N,
        (OMA.S_oeis_a275322.factor (2 * m) * OMA.S_oeis_a275322.factor (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]

private lemma prod_even_eq_GammaSeq {N : ℕ} (hN : 1 ≤ N) :
    ∏ k ∈ Finset.range (2 * N), OMA.S_oeis_a275322.factor k =
      (Real.GammaSeq (3 / 4) N ^ 2 /
        (Real.GammaSeq (1 / 4) N * Real.GammaSeq (5 / 4) N)) *
      (((3 / 4 : ℝ) + N) ^ 2 / (((1 / 4 : ℝ) + N) * ((5 / 4 : ℝ) + N))) := by
  rw [prod_range_two_mul]
  simp_rw [factor_pair, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  unfold Real.GammaSeq
  have hNpos : (0 : ℝ) < N := by positivity
  have hpow : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) := by
    rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num
  have hfac : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hp1 : (N : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have hp5 : (N : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have hprod1 : ∏ j ∈ Finset.range N, ((1 / 4 : ℝ) + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have hprod3 : ∏ j ∈ Finset.range N, ((3 / 4 : ℝ) + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have hprod5 : ∏ j ∈ Finset.range N, ((5 / 4 : ℝ) + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have ht1 : (1 / 4 : ℝ) + N ≠ 0 := by positivity
  have ht3 : (3 / 4 : ℝ) + N ≠ 0 := by positivity
  have ht5 : (5 / 4 : ℝ) + N ≠ 0 := by positivity
  simp_rw [Finset.prod_range_succ]
  rw [div_pow, mul_pow, hpow]
  field_simp

private lemma tendsto_ratio_quad :
    Tendsto (fun N : ℕ => (((3 / 4 : ℝ) + N) ^ 2 / (((1 / 4 : ℝ) + N) * ((5 / 4 : ℝ) + N))))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun N : ℕ => ((3 / 4 : ℝ) * (N : ℝ)⁻¹ + 1) ^ 2) atTop (𝓝 1) := by
    have := ((hinv.const_mul (3 / 4 : ℝ)).add_const 1).pow 2
    simpa using this
  have hden : Tendsto (fun N : ℕ => ((1 / 4 : ℝ) * (N : ℝ)⁻¹ + 1) * ((5 / 4 : ℝ) * (N : ℝ)⁻¹ + 1))
      atTop (𝓝 1) := by
    have h1 := (hinv.const_mul (1 / 4 : ℝ)).add_const 1
    have h5 := (hinv.const_mul (5 / 4 : ℝ)).add_const 1
    simpa using h1.mul h5
  have hq : Tendsto (fun N : ℕ =>
      ((3 / 4 : ℝ) * (N : ℝ)⁻¹ + 1) ^ 2 /
        (((1 / 4 : ℝ) * (N : ℝ)⁻¹ + 1) * ((5 / 4 : ℝ) * (N : ℝ)⁻¹ + 1)))
      atTop (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rwa [div_one] at h
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tendsto_factor_even :
    Tendsto (fun N : ℕ => OMA.S_oeis_a275322.factor (2 * N)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun N : ℕ => (4 + (N : ℝ)⁻¹) / (4 + 3 * (N : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 4 + (N : ℝ)⁻¹) atTop (𝓝 4) := by
      simpa using tendsto_const_nhds.add hinv
    have h2 : Tendsto (fun N : ℕ => 4 + 3 * (N : ℝ)⁻¹) atTop (𝓝 4) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul 3)
    rw [show (1 : ℝ) = 4 / 4 by norm_num]
    exact h1.div h2 (by norm_num)
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [factor_two_mul]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tendsto_prod_even :
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.range (2 * N), OMA.S_oeis_a275322.factor k)
      atTop (𝓝 (4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2)) := by
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG54_eq : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hlim : Real.Gamma (3 / 4) ^ 2 / (Real.Gamma (1 / 4) * Real.Gamma (5 / 4)) * 1 =
      4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2 := by
    rw [hG54_eq]
    field_simp
  rw [← hlim]
  have h1 : Tendsto (fun N : ℕ =>
      Real.GammaSeq (3 / 4) N ^ 2 /
        (Real.GammaSeq (1 / 4) N * Real.GammaSeq (5 / 4) N))
      atTop (𝓝 (Real.Gamma (3 / 4) ^ 2 / (Real.Gamma (1 / 4) * Real.Gamma (5 / 4)))) := by
    exact ((Real.GammaSeq_tendsto_Gamma (3 / 4)).pow 2).div
      ((Real.GammaSeq_tendsto_Gamma (1 / 4)).mul (Real.GammaSeq_tendsto_Gamma (5 / 4)))
      (mul_ne_zero hG14 hG54)
  refine (h1.mul tendsto_ratio_quad).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (prod_even_eq_GammaSeq hN).symm

private lemma tendsto_prod_all :
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, OMA.S_oeis_a275322.factor k)
      atTop (𝓝 (4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2)) := by
  set L := 4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2
  have hodd : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range (2 * N + 1), OMA.S_oeis_a275322.factor k)
      atTop (𝓝 L) := by
    have hmul : Tendsto (fun N : ℕ =>
        (∏ k ∈ Finset.range (2 * N), OMA.S_oeis_a275322.factor k) *
          OMA.S_oeis_a275322.factor (2 * N)) atTop (𝓝 L) := by
      have h := tendsto_prod_even.mul tendsto_factor_even
      rwa [mul_one] at h
    exact hmul.congr fun N => (Finset.prod_range_succ _ _).symm
  rw [Filter.tendsto_atTop']
  intro U hU
  obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop'.mp tendsto_prod_even U hU
  obtain ⟨N2, hN2⟩ := Filter.tendsto_atTop'.mp hodd U hU
  refine ⟨2 * max N1 N2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact hN1 m (by omega)
  · exact hN2 m (by omega)

/-! ### Step 2: Gauss's AGM invariance -/

private noncomputable def ellI (a b : ℝ) : ℝ :=
  ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
    1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

private noncomputable def ellJ (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))

private lemma ellI_eq_ellJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellI a b = ellJ a b := by
  let f : ℝ → ℝ := fun θ => b * Real.tan θ
  have himg : f '' Ioo 0 (Real.pi / 2) = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi, f]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi)
    · intro ht
      refine ⟨Real.arctan (t / b), ⟨Real.arctan_pos.mpr (div_pos ht hb),
        Real.arctan_lt_pi_div_two _⟩, ?_⟩
      rw [Real.tan_arctan, mul_div_cancel₀ _ hb.ne']
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (b / Real.cos θ ^ 2) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    have ht := (Real.hasDerivAt_tan hcos).const_mul b
    rw [mul_one_div] at ht
    exact ht.hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have htan : Real.tan x = Real.tan y := mul_left_cancel₀ hb.ne' hxy
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ htan
  unfold ellJ ellI
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hden_pos : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by positivity
  simp only [smul_eq_mul, f, abs_of_pos (div_pos hb (sq_pos_of_pos hcos))]
  have halg : ((b * Real.tan θ) ^ 2 + a ^ 2) * ((b * Real.tan θ) ^ 2 + b ^ 2) =
      (b / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have hc : Real.cos θ ≠ 0 := hcos.ne'
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hb (sq_pos_of_pos hcos)).le]
  have hbcos : b / Real.cos θ ^ 2 ≠ 0 := (div_pos hb (sq_pos_of_pos hcos)).ne'
  field_simp

private lemma integrable_ellJ_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))) := by
  set c := min a b
  have hc : 0 < c := lt_min ha hb
  have hca : c ≤ a := min_le_left a b
  have hcb : c ≤ b := min_le_right a b
  have hdom : Integrable (fun t : ℝ => (1 / c ^ 2) * ((t / c) ^ 2 + 1)⁻¹) := by
    have h0 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    have h1 : Integrable (fun t : ℝ => ((t / c) ^ 2 + 1)⁻¹) := by
      have := h0.comp_div hc.ne'
      exact this.congr (Filter.Eventually.of_forall fun t => by ring_nf)
    exact h1.const_mul (1 / c ^ 2)
  have hcont : Continuous (fun t : ℝ => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))) := by
    refine continuous_const.div ?_ (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
    rw [sq]
    gcongr
  have hsqrt : t ^ 2 + c ^ 2 ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
    exact Real.sqrt_le_sqrt hsq
  calc
    1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))
        ≤ 1 / (t ^ 2 + c ^ 2) := one_div_le_one_div_of_le (by positivity) hsqrt
    _ = (1 / c ^ 2) * ((t / c) ^ 2 + 1)⁻¹ := by
        have hc0 : c ≠ 0 := hc.ne'
        field_simp

private lemma integral_univ_eq_two_mul_ellJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) = 2 * ellJ a b := by
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))
  have hint : Integrable g := integrable_ellJ_integrand ha hb
  have hunion : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
  have hsplit : ∫ t : ℝ, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t := by
    rw [← setIntegral_univ, ← hunion, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hneg : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g t := by
    rw [integral_Iic_eq_integral_Iio]
    have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x
      simp only [mem_image, mem_Ioi, mem_Iio]
      constructor
      · rintro ⟨t, ht, rfl⟩; linarith
      · intro hx; exact ⟨-x, by linarith, neg_neg x⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [g]
  rw [hsplit, hneg, two_mul]
  rfl

private lemma ellJ_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellJ (Real.sqrt (a * b)) ((a + b) / 2) = ellJ a b := by
  set a' := Real.sqrt (a * b)
  set b' := (a + b) / 2
  have ha' : 0 < a' := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hb' : 0 < b' := by positivity
  let u : ℝ → ℝ := fun t => (t - a * b / t) / 2
  have himg : u '' Ioi (0 : ℝ) = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, u]
    refine ⟨y + Real.sqrt (y ^ 2 + a * b), ?_, ?_⟩
    · have h1 : y ^ 2 < y ^ 2 + a * b := by linarith [mul_pos ha hb]
      have h2 : |y| < Real.sqrt (y ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) h1
      linarith [neg_le_abs y]
    · have hpos : 0 < y + Real.sqrt (y ^ 2 + a * b) := by
        have h1 : y ^ 2 < y ^ 2 + a * b := by linarith [mul_pos ha hb]
        have h2 : |y| < Real.sqrt (y ^ 2 + a * b) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg y) h1
        linarith [neg_le_abs y]
      have hsq : Real.sqrt (y ^ 2 + a * b) ^ 2 = y ^ 2 + a * b :=
        Real.sq_sqrt (by positivity)
      field_simp [hpos.ne']
      nlinarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt u ((1 + a * b / t ^ 2) / 2) (Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun x : ℝ => x - a * b / x) (1 + a * b / t ^ 2) t := by
      have hd := (hasDerivAt_id t).sub ((hasDerivAt_inv ht0).const_mul (a * b))
      have hfn : (fun x : ℝ => x - a * b / x) = (id - fun y : ℝ => a * b * y⁻¹) := by
        funext x; simp [div_eq_mul_inv]
      have hde : (1 : ℝ) - a * b * -(t ^ 2)⁻¹ = 1 + a * b / t ^ 2 := by
        rw [div_eq_mul_inv]; ring
      rw [hfn, ← hde]
      exact hd
    exact (h1.div_const 2).hasDerivWithinAt
  have hinj : InjOn u (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    dsimp only [u] at hxy
    have h1 : x - a * b / x = y - a * b / y := by linarith
    have h2 : (x - y) * (x * y + a * b) = 0 := by
      have hx0 : x ≠ 0 := hx.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have h3 : x * y * (x - a * b / x) = x * y * (y - a * b / y) := congrArg (x * y * ·) h1
      field_simp at h3
      linarith
    rcases mul_eq_zero.mp h2 with hxy' | hpos
    · linarith
    · linarith [mul_pos hx hy, mul_pos ha hb]
  have hmain : 2 * ellJ a' b' = 2 * ellJ a b := by
    rw [← integral_univ_eq_two_mul_ellJ ha' hb', ← setIntegral_univ, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    unfold ellJ
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have hdu : 0 < (1 + a * b / t ^ 2) / 2 := by positivity
    simp only [smul_eq_mul, abs_of_pos hdu]
    have ha'sq : a' ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    have halg : ((u t) ^ 2 + a' ^ 2) * ((u t) ^ 2 + b' ^ 2) =
        ((1 + a * b / t ^ 2) / 4) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [ha'sq]
      simp only [u, b']
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
      ring
    rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 + a * b / t ^ 2) / 4)]
    have hdu4 : (1 + a * b / t ^ 2) / 4 ≠ 0 := by positivity
    field_simp
    ring
  linarith

private lemma ellI_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellI (Real.sqrt (a * b)) ((a + b) / 2) = ellI a b := by
  rw [ellI_eq_ellJ (Real.sqrt_pos.mpr (mul_pos ha hb)) (by positivity),
    ellJ_agm_step ha hb, ← ellI_eq_ellJ ha hb]

private lemma ellI_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.pi / (2 * b) ≤ ellI a b ∧ ellI a b ≤ Real.pi / (2 * a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hvol : (volume (Ioo (0 : ℝ) (Real.pi / 2))).toReal = Real.pi / 2 := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hcont : ContinuousOn (fun θ : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))
      (Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ _ => ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · have hge : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) hge)).ne'
  have hint : IntegrableOn (fun θ : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))
      (Ioo 0 (Real.pi / 2)) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hconst_b : IntegrableOn (fun _ : ℝ => 1 / b) (Ioo 0 (Real.pi / 2)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hconst_a : IntegrableOn (fun _ : ℝ => 1 / a) (Ioo 0 (Real.pi / 2)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  constructor
  · have hle : ∫ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 / b : ℝ) ≤ ellI a b := by
      refine setIntegral_mono_on hconst_b hint measurableSet_Ioo fun θ _ => ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
      have hle' : a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 ≤ b ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hge' : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hsq : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≤ b :=
        Real.sqrt_le_iff.mpr ⟨hb.le, hle'⟩
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) hge')) hsq
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
    linarith [show Real.pi / 2 * (1 / b) = Real.pi / (2 * b) by ring]
  · have hge : ellI a b ≤ ∫ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 / a : ℝ) := by
      refine setIntegral_mono_on hint hconst_a measurableSet_Ioo fun θ _ => ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
      have hge' : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hsq : a ≤ Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) :=
        Real.le_sqrt_of_sq_le hge'
      exact one_div_le_one_div_of_le ha hsq
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hge
    linarith [show Real.pi / 2 * (1 / a) = Real.pi / (2 * a) by ring]

private lemma coe_nnreal_sqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]

private lemma ellI_one_sqrt_two_eq_pi_div_two_agm :
    ellI 1 (Real.sqrt 2) = Real.pi / (2 * (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)) := by
  let p : ℕ → ℝ≥0 × ℝ≥0 := NNReal.agmSequences 1 (NNReal.sqrt 2)
  have h1_le_sqrt2 : (1 : ℝ≥0) ≤ NNReal.sqrt 2 := by
    rw [NNReal.le_sqrt_iff_sq_le]
    norm_num
  have hpos1 : ∀ n, (0 : ℝ) < ((p n).1 : ℝ) := by
    intro n
    have h0 : (1 : ℝ≥0) ≤ (p 0).1 := by
      rw [show p 0 = (NNReal.sqrt (1 * NNReal.sqrt 2), (1 + NNReal.sqrt 2) / 2) from rfl]
      exact (NNReal.le_gm_and_am_le h1_le_sqrt2).1
    have hn : (1 : ℝ≥0) ≤ (p n).1 := h0.trans (NNReal.agmSequences_fst_monotone (Nat.zero_le n))
    have : (1 : ℝ) ≤ ((p n).1 : ℝ) := hn
    linarith
  have hinv : ∀ n, ellI ((p n).1 : ℝ) ((p n).2 : ℝ) = ellI 1 (Real.sqrt 2) := by
    intro n
    induction n with
    | zero =>
      simp only [p, NNReal.agmSequences_zero, coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_one,
        NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      exact ellI_agm_step zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    | succ n ih =>
      rw [show p (n + 1) = (NNReal.sqrt ((p n).1 * (p n).2), ((p n).1 + (p n).2) / 2) from
        NNReal.agmSequences_succ']
      simp only [coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      have hpos2 : (0 : ℝ) < ((p n).2 : ℝ) :=
        lt_of_lt_of_le (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)
      rw [ellI_agm_step (hpos1 n) hpos2, ih]
  set M : ℝ := (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)
  have hMpos : 0 < M := by
    have : (0 : ℝ≥0) < NNReal.agm 1 (NNReal.sqrt 2) :=
      NNReal.agm_pos zero_lt_one (by rw [NNReal.sqrt_pos]; norm_num)
    exact this
  have hta : Tendsto (fun n => ((p n).1 : ℝ)) atTop (𝓝 M) :=
    (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm
  have htb : Tendsto (fun n => ((p n).2 : ℝ)) atTop (𝓝 M) :=
    (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm
  have hle : Real.pi / (2 * M) ≤ ellI 1 (Real.sqrt 2) := by
    have ht : Tendsto (fun n => Real.pi / (2 * ((p n).2 : ℝ))) atTop (𝓝 (Real.pi / (2 * M))) :=
      tendsto_const_nhds.div (htb.const_mul 2) (by positivity)
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => by
      rw [← hinv n]
      exact (ellI_bounds (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)).1)
  have hge : ellI 1 (Real.sqrt 2) ≤ Real.pi / (2 * M) := by
    have ht : Tendsto (fun n => Real.pi / (2 * ((p n).1 : ℝ))) atTop (𝓝 (Real.pi / (2 * M))) :=
      tendsto_const_nhds.div (hta.const_mul 2) (by positivity)
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => by
      rw [← hinv n]
      exact (ellI_bounds (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)).2)
  exact le_antisymm hge hle

/-! ### Step 3: Evaluation of `I(1, sqrt 2)` via the Beta integral -/

private lemma ellI_one_sqrt_two_eq_integral_quartic :
    ellI 1 (Real.sqrt 2) = ∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have himg : Real.sin '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith),
        (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hpi.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi).trans_eq Real.sin_pi_div_two⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.arcsin t, ⟨Real.arcsin_pos.mpr ht0, ?_⟩, Real.sin_arcsin (by linarith) (by linarith)⟩
      have hle := Real.arcsin_le_pi_div_two t
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have := congrArg Real.sin heq
        rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_pi_div_two] at this
        linarith
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt Real.sin (Real.cos θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt
  have hinj : InjOn Real.sin (Ioo 0 (Real.pi / 2)) := by
    have hsub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    exact Real.strictMonoOn_sin.injOn.mono hsub
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  unfold ellI
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  simp only [smul_eq_mul, abs_of_pos hcos]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1 : 1 - Real.sin θ ^ 4 = Real.cos θ ^ 2 * (1 + Real.sin θ ^ 2) := by nlinarith
  have h2 : (1 : ℝ) ^ 2 * Real.cos θ ^ 2 + Real.sqrt 2 ^ 2 * Real.sin θ ^ 2 =
      1 + Real.sin θ ^ 2 := by
    rw [Real.sq_sqrt zero_le_two]
    nlinarith
  rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos.le]
  have hcos0 : Real.cos θ ≠ 0 := hcos.ne'
  field_simp

private lemma four_mul_ellI_eq_beta_real :
    4 * ellI 1 (Real.sqrt 2) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
  let f : ℝ → ℝ := fun t => t ^ 4
  have himg : f '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨pow_pos ht0 4, pow_lt_one₀ ht0.le ht1 (by norm_num)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (by norm_num)⟩, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt f (4 * t ^ 3) (Ioo 0 1) t := by
    intro t _
    have := hasDerivAt_pow 4 t
    simpa using this.hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    have h4 : (4 : ℕ) ≠ 0 := by norm_num
    exact (pow_left_inj₀ hx.1.le hy.1.le h4).mp hxy
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ellI_one_sqrt_two_eq_integral_quartic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have h4t3 : 0 < 4 * t ^ 3 := by positivity
  simp only [smul_eq_mul, f, abs_of_pos h4t3]
  have hpow1 : (t ^ 4) ^ ((1 / 4 : ℝ) - 1) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le]
    norm_num
  have hpow2 : (1 - t ^ 4) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    have hpos : 0 ≤ 1 - t ^ 4 := by
      have : t ^ 4 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
      linarith
    norm_num
    rw [Real.rpow_neg hpos, Real.sqrt_eq_rpow]
  rw [hpow1, hpow2]
  have ht3 : t ^ 3 ≠ 0 := (pow_pos ht0 3).ne'
  field_simp

private lemma ellI_one_sqrt_two_eq_Gamma :
    ellI 1 (Real.sqrt 2) = Real.Gamma (1 / 4) * Real.sqrt Real.pi / (4 * Real.Gamma (3 / 4)) := by
  have hbeta : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) / Complex.Gamma (3 / 4 : ℂ) := by
    have h := Complex.betaIntegral_eq_Gamma_mul_div (1 / 4 : ℂ) (1 / 2 : ℂ) (by norm_num) (by norm_num)
    rwa [show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num] at h
  have hbeta_re : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hof : (∫ u in Ioo (0 : ℝ) 1,
        ((u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) =
        ((∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    push_cast
    rw [show (1 / 4 : ℂ) - 1 = (((1 / 4 : ℝ) - 1 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) - 1 = (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hu0, ← Complex.ofReal_cpow hu1]
  have hrhs : Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) / Complex.Gamma (3 / 4 : ℂ) =
      ((Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    norm_num
  have heq : ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) =
      Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) := by
    exact Complex.ofReal_injective (by rw [← hbeta_re, hbeta, hrhs])
  rw [← four_mul_ellI_eq_beta_real, Real.Gamma_one_half_eq] at heq
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp at heq ⊢
  linarith

private lemma C_eq_Gamma_ratio :
    OMA.S_oeis_a275322.C = 4 * Real.Gamma (3 / 4) ^ 2 / Real.Gamma (1 / 4) ^ 2 := by
  unfold OMA.S_oeis_a275322.C
  set M : ℝ := (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)
  have hMpos : 0 < M := by
    have : (0 : ℝ≥0) < NNReal.agm 1 (NNReal.sqrt 2) :=
      NNReal.agm_pos zero_lt_one (by rw [NNReal.sqrt_pos]; norm_num)
    exact this
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hI : Real.pi / (2 * M) = Real.Gamma (1 / 4) * Real.sqrt Real.pi / (4 * Real.Gamma (3 / 4)) := by
    rw [← ellI_one_sqrt_two_eq_pi_div_two_agm, ellI_one_sqrt_two_eq_Gamma]
  have hM : M = 2 * Real.sqrt Real.pi * Real.Gamma (3 / 4) / Real.Gamma (1 / 4) := by
    have h1 : Real.pi * (4 * Real.Gamma (3 / 4)) =
        2 * M * (Real.Gamma (1 / 4) * Real.sqrt Real.pi) := by
      field_simp at hI
      linarith
    have h2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have h3 : (Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4))) * Real.sqrt Real.pi =
        (2 * M * Real.Gamma (1 / 4)) * Real.sqrt Real.pi := by
      calc
        (Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4))) * Real.sqrt Real.pi
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (4 * Real.Gamma (3 / 4)) := by ring
        _ = Real.pi * (4 * Real.Gamma (3 / 4)) := by rw [h2]
        _ = 2 * M * (Real.Gamma (1 / 4) * Real.sqrt Real.pi) := h1
        _ = (2 * M * Real.Gamma (1 / 4)) * Real.sqrt Real.pi := by ring
    have h4 : Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4)) = 2 * M * Real.Gamma (1 / 4) :=
      mul_right_cancel₀ hspi.ne' h3
    field_simp [hG14]
    linarith
  rw [hM]
  have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  field_simp [hG14, hpi.ne']
  nlinarith

end OMA.P_oeis_a275322

theorem OMA.solution : type_of% @OMA.S_oeis_a275322.main := by
  rw [OMA.P_oeis_a275322.C_eq_Gamma_ratio]
  exact OMA.P_oeis_a275322.tendsto_prod_all
