import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.P_arxiv_2509_17590

lemma gauss_moment (b : ℝ) (hb : 0 < b) :
    ∫ x in Ioi (0:ℝ), x * Real.exp (-b * x ^ 2) = (2 * b)⁻¹ := by
  have A : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun x => -(2 * b)⁻¹ * Real.exp (-b * x ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x _
    refine (((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2 * b)⁻¹)).congr_deriv ?_
    simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
    field_simp
  have B : Tendsto (fun x : ℝ => -(2 * b)⁻¹ * Real.exp (-b * x ^ 2)) atTop (𝓝 (-(2 * b)⁻¹ * 0)) :=
    Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hb)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' A (integrable_mul_exp_neg_mul_sq hb).integrableOn B]
  simp

lemma lgauss (σ : ℝ) (hσ : 0 < σ ^ 2) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) =
      ENNReal.ofReal (σ ^ 2) := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mul_exp_neg_mul_sq hb).integrableOn]
  · rw [gauss_moment _ hb]
    congr 1
    field_simp
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)

end OMA.P_arxiv_2509_17590

open OMA.P_arxiv_2509_17590 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  have tail : ∀ t : ℝ, 0 < t →
      P {ω | t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
    intro t ht
    set l := t / σ ^ 2 with hl
    have hl0 : 0 < l := div_pos ht hσ
    have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (l * X ω))) P :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX.const_mul l))).aemeasurable
    have hmk := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp (l * t)))
    have hsub : {ω | t ≤ X ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (l * t)) ≤ ENNReal.ofReal (Real.exp (l * X ω))} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hl0.le))
    have h1 : P {ω | t ≤ X ω} * ENNReal.ofReal (Real.exp (l * t)) ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) := by
      rw [mul_comm]
      refine le_trans ?_ (hmk.trans (hmgf l hl0))
      gcongr
    have hpos : ENNReal.ofReal (Real.exp (l * t)) ≠ 0 := by simp [Real.exp_pos]
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2
    rw [hl]
    field_simp
    ring
  have hY : (fun ω => ENNReal.ofReal ((max (X ω - a) 0) ^ 2)) =
      fun ω => ENNReal.ofReal ((max (X ω - a) 0) ^ (2:ℝ)) := by
    funext ω; rw [Real.rpow_two]
  rw [hY, lintegral_rpow_eq_lintegral_meas_le_mul P (f := fun ω => max (X ω - a) 0)
    (Eventually.of_forall (fun ω => le_max_right _ _)) (by fun_prop) two_pos]
  have hbound : ∀ t ∈ Ioi (0:ℝ), P {ω | t ≤ max (X ω - a) 0} * ENNReal.ofReal (t ^ ((2:ℝ) - 1)) ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
        ENNReal.ofReal (t * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) := by
    intro t ht
    have ht : 0 < t := ht
    have hset : {ω | t ≤ max (X ω - a) 0} = {ω | t + a ≤ X ω} := by
      ext ω
      simp only [mem_ofPred_eq, le_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; left; linarith
    rw [hset, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    calc P {ω | t + a ≤ X ω} * ENNReal.ofReal t
        ≤ ENNReal.ofReal (Real.exp (-((t + a) ^ 2 / (2 * σ ^ 2)))) * ENNReal.ofReal t := by
          gcongr; exact tail _ (by linarith)
      _ = ENNReal.ofReal (Real.exp (-((t + a) ^ 2 / (2 * σ ^ 2))) * t) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2))) *
            (t * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_left_comm, ← Real.exp_add, mul_comm]
          apply mul_le_mul_of_nonneg_left _ ht.le
          apply Real.exp_le_exp.2
          have key : a ^ 2 / (2 * σ ^ 2) + 1 / (2 * σ ^ 2) * t ^ 2 ≤ (t + a) ^ 2 / (2 * σ ^ 2) := by
            rw [show a ^ 2 / (2 * σ ^ 2) + 1 / (2 * σ ^ 2) * t ^ 2 = (a ^ 2 + t ^ 2) / (2 * σ ^ 2) by
              ring]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          linarith
      _ = _ := ENNReal.ofReal_mul (Real.exp_pos _).le
  calc ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, P {ω | t ≤ max (X ω - a) 0} * ENNReal.ofReal (t ^ ((2:ℝ) - 1))
      ≤ ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
          ENNReal.ofReal (t * Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) := by
        exact mul_le_mul' le_rfl (setLIntegral_mono (by fun_prop) hbound)
    _ = ENNReal.ofReal 2 * (ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
          ENNReal.ofReal (σ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lgauss σ hσ]
    _ = ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
