import OMAStatements.S_mo_371955
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  dsimp only [f]
  have P1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun s hs => ?_)]
    · simp
    · rw [Set.uIcc_of_le ht.1] at hs
      exact Set.indicator_of_mem (show s ∈ Set.Iic (1:ℝ) from hs.2.trans ht.2) _
  have P2 : ∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := by
    intro t ht
    have hi : ∀ a b : ℝ, IntervalIntegrable ((Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)))
        MeasureTheory.volume a b := fun a b =>
      (intervalIntegrable_const (c := (1:ℝ))).mono_fun
        ((MeasureTheory.aestronglyMeasurable_const.indicator measurableSet_Iic))
        (Filter.Eventually.of_forall fun s => by
          by_cases h : s ∈ Set.Iic (1:ℝ) <;> simp [Set.indicator, h])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t), P1 1 ⟨zero_le_one, le_rfl⟩]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (Filter.Eventually.of_forall fun s hs => ?_)]
    · simp
    · rw [Set.uIoc_of_le ht] at hs
      exact Set.indicator_of_notMem (show s ∉ Set.Iic (1:ℝ) from fun h => absurd hs.1 (not_lt.2 h)) _
  refine ⟨P2, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (g := fun t => t) (fun t ht => ?_)]
    · rw [integral_id]
      norm_num
    · rw [Set.uIcc_of_le zero_le_one] at ht
      simp only
      rw [Set.indicator_of_mem (show t ∈ Set.Iic (1:ℝ) from ht.2)]
      ring
  · intro h
    apply not_integrableOn_Ioi_inv (a := (1:ℝ))
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : (1:ℝ) < t := ht
    have ht0 : t ≠ 0 := by linarith
    dsimp only
    rw [P2 t ht1.le]
    field_simp <;> ring
