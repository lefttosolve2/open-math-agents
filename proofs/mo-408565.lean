import OMAStatements.S_mo_408565

namespace OMA.P_mo_408565

open OMA.S_mo_408565

theorem solution : (∀ r, V r = max (min r 1) 0) ∧ ¬ DifferentiableAt ℝ V 0 := by
  have hV : ∀ r, V r = max (min r 1) 0 := by
    intro r
    have hset : {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    unfold V
    rw [hset, Real.volume_Ioo, sub_zero]
    by_cases h : 0 ≤ min r 1
    · rw [ENNReal.toReal_ofReal h, max_eq_left h]
    · push_neg at h
      rw [ENNReal.ofReal_of_nonpos (le_of_lt h), ENNReal.toReal_zero, max_eq_right (le_of_lt h)]
  refine ⟨hV, ?_⟩
  intro hdiff
  have hd_left : HasDerivWithinAt V 0 (Set.Iic 0) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic 0) 0 :=
      hasDerivWithinAt_const 0 (Set.Iic 0) 0
    refine h0.congr (fun x hx => ?_) (by simp [hV])
    rw [hV]
    have hx' : x ≤ 0 := hx
    simp [min_eq_left (hx'.trans zero_le_one), max_eq_right hx']
  have hd_right : HasDerivWithinAt V 1 (Set.Icc 0 1) 0 := by
    have h1 : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.Icc 0 1) 0 :=
      hasDerivWithinAt_id 0 (Set.Icc 0 1)
    refine h1.congr (fun x hx => ?_) (by simp [hV])
    rw [hV, min_eq_left hx.2, max_eq_left hx.1]
  have heq0 : deriv V 0 = 0 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic 0) hdiff.hasDerivAt.hasDerivWithinAt hd_left
  have heq1 : deriv V 0 = 1 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
      hdiff.hasDerivAt.hasDerivWithinAt hd_right
  linarith

end OMA.P_mo_408565

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := OMA.P_mo_408565.solution
