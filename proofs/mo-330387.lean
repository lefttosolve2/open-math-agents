import OMAStatements.S_mo_330387
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  have key : ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0:ℝ)..t, (Set.Iic (1:ℝ)).indicator (fun _ : ℝ => (1:ℝ)) s) = min t 1 := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, MeasureTheory.setIntegral_const,
      Real.volume_real_Ioc_of_le (le_min ht zero_le_one)]
    simp
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := by
    intro t ht
    rw [key t ht.1, min_eq_left ht.2]
  have h2 : ∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := by
    intro t ht
    rw [key t (by linarith), min_eq_right ht]
  refine ⟨h1, h2, fun hdiff => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t,
      (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) d 1 := ⟨_, hdiff.hasDerivAt⟩
  have hR : HasDerivWithinAt (fun _ : ℝ => (1:ℝ)) d (Set.Ici 1) 1 :=
    hd.hasDerivWithinAt.congr (fun t ht => (h2 t ht).symm) (h2 1 le_rfl).symm
  have e0 : d = 0 := (uniqueDiffWithinAt_Ici (1:ℝ)).eq_deriv _ hR
    (hasDerivAt_const (1:ℝ) (1:ℝ)).hasDerivWithinAt
  have hL : HasDerivWithinAt (fun t : ℝ => t) d (Set.Icc 0 1) 1 :=
    hd.hasDerivWithinAt.congr (fun t ht => (h1 t ht).symm) (h1 1 ⟨zero_le_one, le_rfl⟩).symm
  have e1 : d = 1 := (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _ hL
    (hasDerivAt_id' (1:ℝ)).hasDerivWithinAt
  rw [e0] at e1
  exact zero_ne_one e1
