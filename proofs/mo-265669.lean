import OMAStatements.S_mo_265669

open MeasureTheory Complex OMA.S_mo_265669
open scoped ComplexConjugate

private noncomputable def character (t x : ℝ) : ℂ :=
  exp (((t * x : ℝ) : ℂ) * I)

@[local simp] private theorem norm_character (t x : ℝ) : ‖character t x‖ = 1 :=
  norm_exp_ofReal_mul_I (t * x)

private theorem integrable_character_mul {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x ↦ character t x * f x) := by
  have hm : Continuous (character t) := by unfold character; fun_prop
  apply hf.mono (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  simp

private theorem conj_character (t x : ℝ) : conj (character t x) = character (-t) x := by
  simp [character, ← exp_conj, neg_mul, mul_neg]

-- Use the uniqueness theorem for characteristic functions on two finite positive measures.
private theorem real_density_zero {u : ℝ → ℝ} (hu : Integrable u)
    (h : ∀ t, (∫ x, character t x * (u x : ℂ)) = 0) : u =ᵐ[volume] 0 := by
  let μ := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (u x))
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (-u x))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hu.hasFiniteIntegral
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hu.neg.hasFiniteIntegral
  have hp := hu.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable (fun x ↦ ENNReal.ofReal (-u x)) volume :=
    hu.aemeasurable.neg.ennreal_ofReal
  have weight_eq (v : ℝ) : (ENNReal.ofReal v).toReal = max v 0 := by
    rw [ENNReal.ofReal, ENNReal.coe_toReal, Real.coe_toNNReal']
  have weight_integrable (v : ℝ → ℝ) (hv : Integrable v) (t : ℝ) :
      Integrable (fun x ↦ (ENNReal.ofReal (v x)).toReal • character t x) := by
    have hnorm : Integrable (fun x ↦ (↑(Real.toNNReal (v x)) : ℝ)) := hv.real_toNNReal
    apply hnorm.mono'
    · have hc : Continuous (character t) := by unfold character; fun_prop
      exact hv.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
        hc.aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_smul, norm_character, mul_one, weight_eq, Real.coe_toNNReal',
        Real.norm_eq_abs, abs_of_nonneg (le_max_right (v x) 0), le_rfl]
  have heq : μ = ν := by
    apply Measure.ext_of_charFun
    funext t
    have hc (ρ : Measure ℝ) : charFun ρ t = ∫ x, character t x ∂ρ := by
      simp only [charFun_apply_real, character, ofReal_mul]
    rw [hc μ, hc ν]
    change (∫ x, character t x ∂(volume : Measure ℝ).withDensity _) =
      ∫ x, character t x ∂(volume : Measure ℝ).withDensity _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _,
        integral_withDensity_eq_integral_toReal_smul₀ hn (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    apply sub_eq_zero.mp
    rw [← integral_sub (weight_integrable u hu t) (weight_integrable (fun x ↦ -u x) hu.neg t), ← h t]
    apply integral_congr_ae
    filter_upwards with x
    rw [← sub_smul, weight_eq, weight_eq, max_zero_sub_eq_self,
      Complex.real_smul, mul_comm]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hp hn).mp heq] with x hx
  change ENNReal.ofReal (u x) = ENNReal.ofReal (-u x) at hx
  have hx' := congrArg ENNReal.toReal hx
  simp only [weight_eq] at hx'
  change u x = 0
  linarith [max_zero_sub_eq_self (u x)]

theorem OMA.solution : type_of% @OMA.S_mo_265669.main := by
  intro f g hf hg h
  let u := f - g
  have hu : Integrable u := hf.sub hg
  have hzero (t : ℝ) : (∫ x, character t x * u x) = 0 := by
    have ht : (∫ x, character t x * f x) = ∫ x, character t x * g x := by
      simpa only [transform, character, neg_neg] using h (-t)
    change (∫ x, character t x * (f x - g x)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (integrable_character_mul hf t) (integrable_character_mul hg t), ht, sub_self]
  have huc : Integrable (fun x ↦ conj (u x)) :=
    Complex.conjCLE.integrable_comp_iff.mpr hu
  have hc (t : ℝ) : (∫ x, character t x * conj (u x)) = 0 := by
    calc
      _ = conj (∫ x, character (-t) x * u x) := by
        rw [← integral_conj]
        simp [map_mul, conj_character]
      _ = 0 := by rw [hzero, map_zero]
  have hparts (t : ℝ) :
      (∫ x, character t x * (u x + conj (u x))) = 0 ∧
      (∫ x, character t x * (u x - conj (u x))) = 0 := by
    simp only [mul_add, mul_sub, integral_add (integrable_character_mul hu t)
      (integrable_character_mul huc t), integral_sub (integrable_character_mul hu t)
      (integrable_character_mul huc t), hzero, hc, add_zero, sub_zero, and_self]
  have hre : (fun x ↦ (u x).re) =ᵐ[volume] 0 := by
    apply real_density_zero hu.re
    intro t
    change (∫ x, character t x * ((u x).re : ℂ)) = 0
    simp_rw [Complex.re_eq_add_conj, ← mul_div_assoc, integral_div, (hparts t).1, zero_div]
  have him : (fun x ↦ (u x).im) =ᵐ[volume] 0 := by
    apply real_density_zero hu.im
    intro t
    change (∫ x, character t x * ((u x).im : ℂ)) = 0
    simp_rw [Complex.im_eq_sub_conj, ← mul_div_assoc, integral_div, (hparts t).2, zero_div]
  filter_upwards [hre, him] with x hr hi
  apply sub_eq_zero.mp
  exact Complex.ext hr hi
