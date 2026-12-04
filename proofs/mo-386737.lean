import OMAStatements.S_mo_386737
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hint
  have h1 := hint.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have h2 : IntegrableOn (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
      (Icc 0 1) := (integrableOn_Icc_iff_integrableOn_Ioc).mpr h1
  have hg : ContinuousOn (fun v : ℝ => ((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v))⁻¹)
      (Icc 0 1) := by
    apply ContinuousOn.inv₀
    · apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · exact (continuousOn_id.add continuousOn_const).zpow₀ _
            (fun x hx => Or.inl (by simp at hx ⊢; linarith [hx.1]))
        · exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).zpow₀ _
            (fun x hx => Or.inl (by simp at hx ⊢; linarith [hx.1]))
      · fun_prop
    · intro x hx
      have : (0:ℝ) < x + 1 := by linarith [hx.1]
      have : (0:ℝ) < 2 * x + 1 := by linarith [hx.1]
      positivity
  have h3 := h2.mul_continuousOn hg isCompact_Icc
  have h4 : IntegrableOn (fun v : ℝ => v ^ α) (Ioc 0 1) := by
    refine (h3.mono_set Ioc_subset_Icc_self).congr_fun (fun v hv => ?_) measurableSet_Ioc
    have : (0:ℝ) < v + 1 := by linarith [hv.1]
    have : (0:ℝ) < 2 * v + 1 := by linarith [hv.1]
    have : (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) ≠ 0 := by positivity
    show _ * _ = _
    rw [show (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) *
        ((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v))⁻¹ = v ^ α *
        (((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v)) *
        ((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v))⁻¹) by ring, mul_inv_cancel₀ this,
      mul_one]
  have h5 : IntegrableOn (fun v : ℝ => v⁻¹) (Ioc 0 1) := by
    refine Integrable.mono' h4 (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun v hv => ?_)
    have := zpow_le_zpow_right_of_le_one₀ hv.1 hv.2 hα
    rw [zpow_neg_one] at this
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv.1)]
    exact this
  have h6 : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h5
  rw [intervalIntegrable_inv_iff] at h6
  simp at h6
