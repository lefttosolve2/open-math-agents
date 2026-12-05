import OMAStatements.S_mo_386737
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hint
  have hcont : ContinuousOn (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v))
      (Set.Icc 0 1) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · apply ContinuousOn.zpow₀ (continuous_id.add continuous_const).continuousOn
        intro v hv
        left
        have h0 := hv.1
        show v + 1 ≠ 0
        linarith
      · apply ContinuousOn.zpow₀
          ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        intro v hv
        left
        have h0 := hv.1
        show 2 * v + 1 ≠ 0
        linarith
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨v0, hv0mem, hv0min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hv0 : 0 ≤ v0 := hv0mem.1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (v0 + 1) ^ ν * (2 * v0 + 1) ^ k * Real.exp (-p * v0) :=
    ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  have hint1 : IntegrableOn
      (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v)) (Set.Ioc 0 1) :=
    hint.mono_set (fun v hv => hv.1)
  have hinv : IntegrableOn (fun v : ℝ => v⁻¹) (Set.Ioc 0 1) := by
    have hg := hint1.const_mul c⁻¹
    refine Integrable.mono' hg measurable_inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun v hv => ?_)
    show ‖v⁻¹‖ ≤ c⁻¹ * ((v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
    have hmin : c ≤ (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) := by
      rw [hcdef]
      exact isMinOn_iff.mp hv0min v ⟨hv.1.le, hv.2⟩
    have hva : v⁻¹ ≤ v ^ α := by
      obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (by omega : α ≤ 0)
      have hn1 : n ≠ 0 := by omega
      rw [hn, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hv.1 n) (pow_le_of_le_one hv.1.le hv.2 hn1)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv.1)]
    have hfv : (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) =
        ((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v)) * v ^ α := by ring
    rw [hfv]
    calc v⁻¹ = c⁻¹ * (c * v⁻¹) := by field_simp
      _ ≤ c⁻¹ * (((v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v)) * v ^ α) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        exact mul_le_mul hmin hva (inv_nonneg.mpr hv.1.le) (hc.le.trans hmin)
  have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h | h
  · norm_num at h
  · exact h Set.left_mem_uIcc
