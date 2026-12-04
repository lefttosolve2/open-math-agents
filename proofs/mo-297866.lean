import OMAStatements.S_mo_297866
import Mathlib

/-!
Since `a ≤ 1 + a ^ 2`, every first moment is at most `1 + C`. By Tonelli, the expectation of
`∫⁻ t in Icc (-T) T, ‖X (t, ω)‖ₑ` is at most `(1 + C) * (2T)`, hence finite, so this inner
integral is finite for almost every `ω`; for such `ω` the truncated sample path is integrable.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX hCex T
  obtain ⟨C, hC, hCt⟩ := hCex
  have hsq : ∀ a : ℝ≥0∞, a ≤ 1 + a ^ 2 := by
    intro a
    rcases le_total a 1 with h | h
    · exact h.trans le_self_add
    · calc a = a * 1 := (mul_one a).symm
        _ ≤ a * a := by gcongr
        _ = a ^ 2 := (sq a).symm
        _ ≤ 1 + a ^ 2 := le_add_self
  have h1 : ∀ t : ℝ, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ 1 + C := by
    intro t
    calc ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖X (t, ω)‖ₑ ^ 2) ∂P :=
          lintegral_mono (fun ω => hsq _)
      _ = 1 + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ 1 + C := by gcongr; exact hCt t
  have hm2 : Measurable (fun p : Ω × ℝ => ‖X (p.2, p.1)‖ₑ) := (hX.comp measurable_swap).enorm
  have hFm : Measurable (fun ω => ∫⁻ t in Set.Icc (-T) T, ‖X (t, ω)‖ₑ) :=
    hm2.lintegral_prod_right'
  have hF : ∫⁻ ω, (∫⁻ t in Set.Icc (-T) T, ‖X (t, ω)‖ₑ) ∂P < ∞ := by
    calc ∫⁻ ω, (∫⁻ t in Set.Icc (-T) T, ‖X (t, ω)‖ₑ) ∂P
        = ∫⁻ t in Set.Icc (-T) T, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P :=
          lintegral_lintegral_swap (f := fun ω t => ‖X (t, ω)‖ₑ) hm2.aemeasurable
      _ ≤ ∫⁻ _ in Set.Icc (-T) T, (1 + C) := lintegral_mono (fun t => h1 t)
      _ = (1 + C) * volume (Set.Icc (-T) T) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩)
          measure_Icc_lt_top
  filter_upwards [ae_lt_top hFm hF.ne] with ω hω
  have hXt : Measurable (fun t => X (t, ω)) := hX.comp (measurable_id.prodMk measurable_const)
  rw [integrable_indicator_iff measurableSet_Icc]
  exact ⟨hXt.aestronglyMeasurable, hω⟩
