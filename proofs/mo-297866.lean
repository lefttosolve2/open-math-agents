import OMAStatements.S_mo_297866
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.P_mo_297866.le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with h | h
  · exact le_add_right h
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * a := mul_le_mul' le_rfl h
      _ = a ^ 2 := (sq a).symm
      _ ≤ 1 + a ^ 2 := le_add_self

theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX ⟨C, hC, hbound⟩ T
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ t in Set.Icc (-T) T, ‖X (t, ω)‖ₑ with hF
  have hmeasU : Measurable fun p : Ω × ℝ => ‖X (p.2, p.1)‖ₑ :=
    (hX.comp measurable_swap).enorm
  have hFm : Measurable F := by
    have := hmeasU.lintegral_prod_right' (ν := volume.restrict (Set.Icc (-T) T))
    exact this
  have hswap : ∫⁻ ω, F ω ∂P =
      ∫⁻ t in Set.Icc (-T) T, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P := by
    exact lintegral_lintegral_swap (f := fun ω t => ‖X (t, ω)‖ₑ) hmeasU.aemeasurable
  have hinner : ∀ t, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ 1 + C := by
    intro t
    calc ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖X (t, ω)‖ₑ ^ 2) ∂P :=
          lintegral_mono fun ω => OMA.P_mo_297866.le_one_add_sq _
      _ = 1 + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left measurable_const]
          simp
      _ ≤ 1 + C := add_le_add le_rfl (hbound t)
  have hfin : ∫⁻ ω, F ω ∂P < ∞ := by
    rw [hswap]
    calc ∫⁻ t in Set.Icc (-T) T, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ ∫⁻ _ in Set.Icc (-T) T, (1 + C) :=
          lintegral_mono fun t => hinner t
      _ = (1 + C) * volume (Set.Icc (-T) T) := by rw [setLIntegral_const]
      _ < ∞ := by
          apply ENNReal.mul_lt_top
          · exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩
          · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hae := ae_lt_top hFm hfin.ne
  filter_upwards [hae] with ω hω
  rw [integrable_indicator_iff measurableSet_Icc]
  refine ⟨(hX.comp (by fun_prop)).aestronglyMeasurable, ?_⟩
  exact hω
