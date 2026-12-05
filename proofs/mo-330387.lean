import OMAStatements.S_mo_330387

open OMA.S_mo_330387

namespace OMA.P_mo_330387

theorem key (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = min t 1 := by
  rw [intervalIntegral.integral_of_le ht, MeasureTheory.setIntegral_indicator measurableSet_Iic]
  have : Set.Ioc 0 t ∩ Set.Iic 1 = Set.Ioc (0 : ℝ) (min t 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]
    tauto
  rw [this, MeasureTheory.setIntegral_const]
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    simp [MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht]
  · rw [min_eq_right h]
    simp [MeasureTheory.measureReal_def, Real.volume_Ioc]

end OMA.P_mo_330387

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t := by
    intro t ht
    rw [OMA.P_mo_330387.key t ht.1, min_eq_left ht.2]
  have hB : ∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1 := by
    intro t ht
    rw [OMA.P_mo_330387.key t (by linarith), min_eq_right ht]
  refine ⟨hA, hB, ?_⟩
  intro hd
  have h := hd.hasDerivAt
  have h1 : HasDerivWithinAt
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      0 (Set.Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr (fun t ht => hB t ht)
      (hB 1 le_rfl)
  have h2 : HasDerivWithinAt
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s)
      1 (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_id (1 : ℝ) (Set.Icc 0 1)).congr (fun t ht => hA t ht)
      (hA 1 ⟨zero_le_one, le_rfl⟩)
  have e1 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ h.hasDerivWithinAt h1
  have e2 := (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _
    h.hasDerivWithinAt h2
  rw [e1] at e2
  exact zero_ne_one e2
