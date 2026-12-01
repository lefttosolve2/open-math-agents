-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Tactic

/-!
# A uniform Taylor bound for the centered Mellin completion

For the conductor-normalized Fourier series with `‖a n‖ ≤ 2n` and
`α ≥ 1/78`, the half-line formula for an even completion gives a bound of
`4 * 79² * 78²` on its unit circle. Cauchy's estimate then gives that
constant for every Taylor coefficient. These are the constants used in
the local zero certificate for 234446.a1.
-/

open Complex Metric MeasureTheory Set

namespace LeftToSolve.BSD

noncomputable section

/-- The Fourier expansion on the positive imaginary axis at scale `α`. -/
def positiveFourierSeries (a : ℕ → ℂ) (α t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-(α * t)) : ℂ) ^ n

/-- On the half-line used by the Fricke split, the Fourier coefficients
give an explicit exponential majorant. -/
theorem norm_positiveFourierSeries_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * n)
    {α t : ℝ} (hα : 1 / 78 ≤ α) (ht : 1 ≤ t) :
    ‖positiveFourierSeries a α t‖ ≤ 2 * 79 ^ 2 * Real.exp (-((1 / 78) * t)) := by
  let q := Real.exp (-(α * t))
  let Q := Real.exp (-((1 / 78 : ℝ) * t))
  have qpos : 0 < q := Real.exp_pos _
  have Qpos : 0 < Q := Real.exp_pos _
  have qQ : q ≤ Q := Real.exp_le_exp.mpr <|
    neg_le_neg (mul_le_mul_of_nonneg_right hα (zero_le_one.trans ht))
  have Qsmall : Q ≤ 78 / 79 := by
    calc
      Q ≤ Real.exp (-(1 / 78 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (1 / 78 : ℝ)]
  have qnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos qpos]
    exact (qQ.trans Qsmall).trans_lt (by norm_num)
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one qnorm).mul_left (2 : ℝ)
  have hterm (n : ℕ) : ‖a n * (q : ℂ) ^ n‖ ≤ 2 * ((n : ℝ) * q ^ n) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos qpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg qpos.le _)
  have hden : (1 / 79 : ℝ) ≤ 1 - q := by linarith [qQ.trans Qsmall]
  have hineq : q / (1 - q) ^ 2 ≤ Q / (1 / 79 : ℝ) ^ 2 :=
    div_le_div₀ Qpos.le qQ (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 2)
  calc
    ‖positiveFourierSeries a α t‖ ≤ 2 * (q / (1 - q) ^ 2) :=
      tsum_of_norm_bounded hsum hterm
    _ ≤ 2 * (Q / (1 / 79 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hineq (by norm_num)
    _ = _ := by dsimp [Q]; ring

/-- The centered even completion's Mellin representation on `t > 1`. -/
def evenMellinHalfLine (a : ℕ → ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, ((t : ℂ) ^ z + (t : ℂ) ^ (-z)) * positiveFourierSeries a α t

private def mellinMajorant234446 (t : ℝ) : ℝ :=
  (4 * 79 ^ 2) * (t * Real.exp (-((1 / 78) * t)))

private theorem mellinMajorant_integrable :
    IntegrableOn mellinMajorant234446 (Ioi 0) := by
  have gamma : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (by norm_num : 0 < (2 : ℝ))
  have scaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ ↦ Real.exp (-t) * t) 0 (a := 1 / 78) (by norm_num)).mpr
      (by simpa only [mul_zero] using gamma)
  have hfun : (fun t : ℝ ↦ (4 * 79 ^ 2 * 78) *
      (Real.exp (-((1 / 78) * t)) * ((1 / 78) * t))) = mellinMajorant234446 := by
    funext t
    unfold mellinMajorant234446
    ring
  rw [← hfun]
  exact scaled.const_mul (4 * 79 ^ 2 * 78 : ℝ)

private theorem mellinMajorant_mass :
    (∫ t : ℝ in Ioi 0, mellinMajorant234446 t) = 4 * 79 ^ 2 * 78 ^ 2 := by
  have gammaTwo : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (↑(1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 / 78)
    (by norm_num) (by norm_num)
  have h' : (∫ t : ℝ in Ioi 0, t * Real.exp (-((1 / 78) * t))) = (78 : ℝ) ^ 2 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gammaTwo, mul_one,
      Real.rpow_two, show (1 / (1 / 78) : ℝ) = 78 by norm_num] using h
  unfold mellinMajorant234446
  rw [integral_const_mul, h']

/-- The centered Mellin transform is bounded by the Cauchy constant throughout
the closed unit disk. -/
theorem norm_evenMellinHalfLine_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * n)
    {α : ℝ} (hα : 1 / 78 ≤ α) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖evenMellinHalfLine a α z‖ ≤ 4 * 79 ^ 2 * 78 ^ 2 := by
  have powBound (u : ℂ) (hu : ‖u‖ ≤ 1) {t : ℝ} (ht : 1 ≤ t) : ‖(t : ℂ) ^ u‖ ≤ t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht)]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht ((Complex.re_le_norm u).trans hu)
  have integrand (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      ‖((t : ℂ) ^ z + (t : ℂ) ^ (-z)) * positiveFourierSeries a α t‖ ≤
        mellinMajorant234446 t := by
    have ht' : 1 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul]
    have sumBound := (norm_add_le ((t : ℂ) ^ z) ((t : ℂ) ^ (-z))).trans
      (add_le_add (powBound z hz ht') (powBound (-z) (by simpa using hz) ht'))
    have fourierBound := norm_positiveFourierSeries_le ha hα ht'
    exact (mul_le_mul sumBound fourierBound (norm_nonneg _) (by positivity)).trans_eq
      (by unfold mellinMajorant234446; ring)
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have bound := norm_integral_le_of_norm_le
    (mellinMajorant_integrable.mono_set hsub) ((ae_restrict_mem measurableSet_Ioi).mono integrand)
  unfold evenMellinHalfLine
  refine bound.trans (?_ : (∫ t : ℝ in Ioi 1, mellinMajorant234446 t) ≤ _)
  rw [← mellinMajorant_mass]
  apply setIntegral_mono_set mellinMajorant_integrable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : 0 < t := ht
    unfold mellinMajorant234446
    positivity
  · exact Filter.Eventually.of_forall hsub

/-- Cauchy's formula bounds every normalized Taylor coefficient when the
centered completion agrees with the half-line Mellin representation on the circle. -/
theorem centeredMellinTaylorCoeff_le {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (ball 0 1))
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * n) {α : ℝ} (hα : 1 / 78 ≤ α)
    (hMellin : ∀ z ∈ sphere (0 : ℂ) 1, F z = evenMellinHalfLine a α z) (k : ℕ) :
    ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ≤ 4 * 79 ^ 2 * 78 ^ 2 := by
  have hcircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      ‖F z‖ ≤ 4 * 79 ^ 2 * 78 ^ 2 := by
    rw [hMellin z hz]
    exact norm_evenMellinHalfLine_le ha hα (by simpa [mem_sphere_iff_norm] using hz : ‖z‖ = 1).le
  have derivBound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k (by norm_num : (0 : ℝ) < 1) hF hcircle
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)]
  simpa only [one_pow, div_one, mul_comm] using derivBound

private theorem inverse_image_halfLine :
    (fun t : ℝ ↦ t⁻¹) '' Ioi (1 : ℝ) = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans hu), inv_lt_one_of_one_lt₀ hu⟩
  · intro ht
    exact ⟨t⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, inv_inv t⟩

/-- The substitution below the split point supplies the reflected term
of the centered Mellin integral for weight two and root number one. -/
theorem strongEvenMellin_split {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f) (z : ℂ) :
    P.Λ (1 + z) =
      ∫ t : ℝ in Ioi 1, ((t : ℂ) ^ z + (t : ℂ) ^ (-z)) * P.f t := by
  have hswap : (∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ z * P.f t) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-z) * P.f t := by
    rw [← inverse_image_halfLine]
    rw [integral_image_eq_integral_abs_deriv_smul
      (f' := fun t : ℝ ↦ -(t ^ 2)⁻¹) measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_inv (zero_lt_one.trans ht).ne').hasDerivWithinAt)
      inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hfricke := P.h_feq t ht0
    simp only [one_div, hk, hsign, one_mul, hself, Real.rpow_two, ofReal_pow,
      smul_eq_mul] at hfricke
    simp only [hfricke, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
      Complex.real_smul, ofReal_inv, ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr ht0.ne']
    rw [one_div, inv_cpow_ofReal_nonneg ht0.le, cpow_neg, mul_comm]
  have hp : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ z * P.f t) (Ioi 0) := by
    simpa only [MellinConvergent, add_sub_cancel_left, smul_eq_mul] using (hP.hasMellin (1 + z)).1
  have hn : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z) * P.f t) (Ioi 1) := by
    have h := (hP.hasMellin (1 + (-z))).1
    simp only [MellinConvergent, add_sub_cancel_left, smul_eq_mul] at h
    exact h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hpTail := hp.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one))
  rw [hP.Λ_eq, mellin]
  simp only [add_sub_cancel_left, smul_eq_mul, add_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hp.mono_set Ioc_subset_Ioi_self) hpTail,
    integral_Ioc_eq_integral_Ioo, hswap, integral_add hpTail hn, add_comm]

/-- Instantiation for the usual strong functional-equation-pair model.
The Fourier agreement only needs to be checked above the split point. -/
theorem strongEvenMellinTaylorCoeff_le {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * n) {α : ℝ} (hα : 1 / 78 ≤ α)
    (hFourier : EqOn P.f (positiveFourierSeries a α) (Ioi 1)) (k : ℕ) :
    ‖iteratedDeriv k (fun z : ℂ ↦ P.Λ (1 + z)) 0 / (k.factorial : ℂ)‖ ≤ 4 * 79 ^ 2 * 78 ^ 2 := by
  have hShift : Differentiable ℂ (fun z : ℂ ↦ 1 + z) := by fun_prop
  have hEntire : Differentiable ℂ (fun z : ℂ ↦ P.Λ (1 + z)) :=
    hP.differentiable_Λ.comp hShift
  refine centeredMellinTaylorCoeff_le hEntire.diffContOnCl ha hα (fun z _ ↦ ?_) k
  rw [strongEvenMellin_split hP hk hsign hself z, evenMellinHalfLine]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    congrArg (fun v ↦ ((t : ℂ) ^ z + (t : ℂ) ^ (-z)) * v) (hFourier ht)

end

end LeftToSolve.BSD
