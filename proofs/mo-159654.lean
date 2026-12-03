import OMAStatements.S_mo_159654
import Mathlib

namespace OMA.X_mo_159654
open MeasureTheory ProbabilityTheory

theorem pdf_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) : 0 ≤ betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with h
  · have := beta_pos hα hβ
    have h1 : 0 < 1 - x := by linarith [h.2]
    have h2 := Real.rpow_pos_of_pos h.1 (α - 1)
    have h3 := Real.rpow_pos_of_pos h1 (β - 1)
    positivity
  · exact le_refl 0

theorem integral_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x * g x := by
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (betaPDF α β) from (measurable_betaPDFReal α β).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [betaPDF, ENNReal.toReal_ofReal (pdf_nonneg hα hβ x), smul_eq_mul]

theorem integral_pdf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : ∫ x, betaPDFReal α β x = 1 := by
  have h := lintegral_betaPDF_eq_one hα hβ
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (pdf_nonneg hα hβ))
    (measurable_betaPDFReal α β).aestronglyMeasurable]
  rw [show (fun x => ENNReal.ofReal (betaPDFReal α β x)) = betaPDF α β from rfl, h]
  simp

theorem moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    ∫ x, (1 - x) ^ m ∂betaMeasure α β = beta α (β + m) / beta α β := by
  have hβm : 0 < β + m := by positivity
  rw [integral_beta hα hβ]
  have hpt : ∀ x, betaPDFReal α β x * (1 - x) ^ m =
      (beta α (β + m) / beta α β) * betaPDFReal α (β + m) x := by
    intro x
    unfold betaPDFReal
    split_ifs with h
    · have h1 : 0 < 1 - x := by linarith [h.2]
      have hb1 := (beta_pos hα hβ).ne'
      have hb2 := (beta_pos hα hβm).ne'
      rw [show β + (m : ℝ) - 1 = (β - 1) + m by ring, Real.rpow_add h1, Real.rpow_natCast]
      field_simp
    · simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_pdf hα hβm, mul_one]

end OMA.X_mo_159654

open MeasureTheory ProbabilityTheory OMA.X_mo_159654 in
theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  have := isProbabilityMeasureBeta hα hβ
  have hae : ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Ioo 0 1 := by
    rw [betaMeasure, ae_withDensity_iff
      (show Measurable (betaPDF α β) from (measurable_betaPDFReal α β).ennreal_ofReal)]
    refine ae_of_all _ fun x hx => ?_
    by_contra h
    apply hx
    rw [betaPDF, betaPDFReal, if_neg (show ¬ (0 < x ∧ x < 1) from h), ENNReal.ofReal_zero]
  set C : ℕ → ℝ := fun n => (1 / (a + 1)) ^ (n + 1) / ((n : ℝ) + 1) with hC
  let F : ℕ → ℝ → ℝ := fun n x => (1 - x) ^ (n + 1) * C n
  have hC0 : ∀ n, 0 ≤ C n := fun n => by simp only [hC]; positivity
  have hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n => F n x) (Real.log (a + 1) - Real.log (x + a)) := by
    intro x hx
    have hu : |(1 - x) / (a + 1)| < 1 := by
      rw [abs_lt]
      constructor
      · have : 0 < (1 - x) / (a + 1) := div_pos (by linarith [hx.2]) (by linarith)
        linarith
      · rw [div_lt_one (by linarith)]
        linarith [hx.1]
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hu
    have e : -Real.log (1 - (1 - x) / (a + 1)) = Real.log (a + 1) - Real.log (x + a) := by
      have : 1 - (1 - x) / (a + 1) = (x + a) / (a + 1) := by field_simp; ring
      rw [this, Real.log_div (by linarith [hx.1]) (by linarith)]
      ring
    rw [← e]
    convert h using 1
    funext n
    simp only [F, hC]
    have ha1 : (a + 1) ≠ 0 := by linarith
    simp only [div_pow, one_pow]
    field_simp
  have hFbound : ∀ n, ∀ᵐ x ∂betaMeasure α β, ‖F n x‖ ≤ C n := by
    intro n
    refine hae.mono fun x hx => ?_
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hC0 n)]
    have h1 : |1 - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    calc |1 - x| ^ (n + 1) * C n ≤ 1 ^ (n + 1) * C n := by
          gcongr
      _ = C n := by ring
  have hFint : ∀ n, Integrable (F n) (betaMeasure α β) := by
    intro n
    refine Integrable.mono' (integrable_const (C n)) ?_ (hFbound n)
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hIF : ∀ n, ∫ x, F n x ∂betaMeasure α β =
      beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
    intro n
    simp only [F]
    rw [integral_mul_const, moment hα hβ (n + 1)]
    simp only [hC]
    push_cast
    rw [show β + ((n : ℝ) + 1) = β + n + 1 by ring]
    ring
  have hsummable : Summable (fun n => ∫ x, ‖F n x‖ ∂betaMeasure α β) := by
    have hg : Summable (fun n : ℕ => (1 / (a + 1)) ^ (n + 1)) := by
      have h0 : (0 : ℝ) ≤ 1 / (a + 1) := by positivity
      have h1 : 1 / (a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      simpa [pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right (1 / (a + 1))
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hg
    have h1 : ∫ x, ‖F n x‖ ∂betaMeasure α β ≤ ∫ _x, C n ∂betaMeasure α β :=
      integral_mono_ae (hFint n).norm (integrable_const _) (hFbound n)
    rw [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    simp only [hC]
    have : (1 / (a + 1)) ^ (n + 1) / ((n : ℝ) + 1) ≤ (1 / (a + 1)) ^ (n + 1) :=
      div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
    exact this
  have hlog_int : Integrable (fun x => Real.log (x + a)) (betaMeasure α β) := by
    refine Integrable.mono' (integrable_const (|Real.log a| + |Real.log (a + 1)|)) ?_ ?_
    · exact (Real.measurable_log.comp (measurable_id.add_const a)).aestronglyMeasurable
    · refine hae.mono fun x hx => ?_
      have l1 : Real.log a ≤ Real.log (x + a) := Real.log_le_log ha (by linarith [hx.1])
      have l2 : Real.log (x + a) ≤ Real.log (a + 1) :=
        Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (a + 1))]
      · linarith [le_abs_self (Real.log (a + 1)), abs_nonneg (Real.log a)]
  have htsum_ae : ∀ᵐ x ∂betaMeasure α β,
      Real.log (x + a) = Real.log (a + 1) - ∑' n, F n x :=
    hae.mono fun x hx => by rw [(hsum x hx).tsum_eq]; ring
  have hT : Integrable (fun x => ∑' n, F n x) (betaMeasure α β) := by
    refine ((integrable_const (Real.log (a + 1))).sub hlog_int).congr ?_
    exact htsum_ae.mono fun x hx => by simp only [Pi.sub_apply]; rw [hx]; ring
  rw [integral_congr_ae htsum_ae, integral_sub (integrable_const _) hT, integral_const,
    probReal_univ, one_smul, ← integral_tsum_of_summable_integral_norm hFint hsummable]
  congr 1
  exact tsum_congr hIF
