import OMAStatements.S_mo_330387
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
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
  refine ⟨P1, P2, fun hd => ?_⟩
  have h1 : HasDerivWithinAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      0 (Set.Ici 1) 1 :=
    (hasDerivWithinAt_const (1:ℝ) _ (1:ℝ)).congr (fun t ht => P2 t ht) (P2 1 le_rfl)
  have h2 : HasDerivWithinAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      1 (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_id (1:ℝ) _).congr (fun t ht => P1 t ht) (P1 1 ⟨zero_le_one, le_rfl⟩)
  have a := (uniqueDiffWithinAt_Ici (1:ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h1
  have b := (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h2
  rw [a] at b
  exact zero_ne_one b
