import OMAStatements.S_mo_297866

open OMA.S_mo_297866
open scoped BigOperators

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX hBound T
  obtain ⟨C, hC, hBound⟩ := hBound
  let W := volume.restrict (Set.Icc (-T) T)
  let : IsFiniteMeasure W := by dsimp [W]; infer_instance
  have hprod : Integrable X (W.prod P) := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hX.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : ℝ, 1 + C ∂W := by
        apply lintegral_mono
        intro t
        calc
          _ ≤ ∫⁻ ω, 1 + ‖X (t, ω)‖ₑ ^ 2 ∂P := by
            apply lintegral_mono
            intro ω
            let a := ‖X (t, ω)‖ₑ
            change a ≤ 1 + a^2
            by_cases ha : a ≤ 1
            · exact ha.trans (le_self_add)
            · calc
                a = a * 1 := (mul_one a).symm
                _ ≤ a^2 := by rw [pow_two]; exact mul_le_mul_right (le_of_not_ge ha) a
                _ ≤ 1 + a^2 := le_add_self
          _ = 1 + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left measurable_const]
            simp
          _ ≤ 1 + C := add_le_add_right (hBound t) _
      _ < ∞ := lintegral_const_lt_top (ENNReal.add_ne_top.mpr ⟨by simp, hC.ne⟩)
  filter_upwards [hprod.prod_left_ae] with ω hω
  exact (integrable_indicator_iff measurableSet_Icc).mpr hω
