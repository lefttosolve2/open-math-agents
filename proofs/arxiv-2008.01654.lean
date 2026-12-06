import OMAStatements.S_arxiv_2008_01654
import Mathlib

open Real Set MeasureTheory

namespace OMA.P_arxiv_2008_01654

lemma deriv_eq {d u : ℝ} (hu : u ∈ Ioo 0 d) :
    HasDerivAt (fun v => arcsin (2 * v / d - 1)) (u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) u := by
  obtain ⟨hu0, hud⟩ := hu
  have hd : 0 < d := hu0.trans hud
  have hdu : 0 < d - u := by linarith
  have hy1 : 2 * u / d - 1 ≠ -1 := by
    intro h; have : 2 * u / d = 0 := by linarith
    rw [div_eq_zero_iff] at this; rcases this with h | h <;> [linarith; linarith]
  have hy2 : 2 * u / d - 1 ≠ 1 := by
    intro h; have : 2 * u / d = 2 := by linarith
    rw [div_eq_iff hd.ne'] at this; linarith
  have hlin : HasDerivAt (fun v : ℝ => 2 * v / d - 1) (2 / d) u := by
    have := ((hasDerivAt_id u).const_mul 2).div_const d |>.sub_const 1
    simpa using this
  have h := (hasDerivAt_arcsin hy1 hy2).comp u hlin
  refine h.congr_deriv ?_
  have hsq : 1 - (2 * u / d - 1) ^ 2 = (2 * √u * √(d - u) / d) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_sqrt hu0.le, sq_sqrt hdu.le]
    field_simp; ring
  have hpos : 0 ≤ 2 * √u * √(d - u) / d := by positivity
  rw [hsq, sqrt_sq hpos, rpow_neg hu0.le, rpow_neg hdu.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have h1 : 0 < √u := sqrt_pos.mpr hu0
  have h2 : 0 < √(d - u) := sqrt_pos.mpr hdu
  field_simp

lemma integral_eq {d : ℝ} (hd : 0 < d) :
    ∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = π := by
  have hcont : ContinuousOn (fun v => arcsin (2 * v / d - 1)) (Icc 0 d) := by fun_prop
  have hnn : ∀ u ∈ Ioo 0 d, 0 ≤ u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) := by
    intro u hu
    have : 0 < d - u := by linarith [hu.2]
    exact mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg this.le _)
  have hint : IntegrableOn (fun u => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) (Ioc 0 d) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun u hu => deriv_eq hu) hnn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont (fun u hu => deriv_eq hu)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mpr hint)]
  have e1 : 2 * d / d - 1 = 1 := by field_simp; ring
  have e0 : 2 * 0 / d - 1 = -1 := by simp
  simp only [e1, e0, arcsin_one, arcsin_neg_one]
  ring

lemma half (d : ℝ) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d = if 0 < d then √π else 0 := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  split_ifs with hd
  · rw [integral_eq hd, Gamma_one_half_eq]
    have : 0 < √π := sqrt_pos.mpr pi_pos
    rw [div_eq_iff this.ne', mul_self_sqrt pi_pos.le]
  · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure, zero_div]

end OMA.P_arxiv_2008_01654

open OMA.P_arxiv_2008_01654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [half, half]
  constructor
  · by_cases h : c + t < x
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
  · by_cases h : x < c + t
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
