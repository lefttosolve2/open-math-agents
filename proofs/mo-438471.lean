import OMAStatements.S_mo_438471

open OMA.S_mo_438471 in
theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨fun A hA => ?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · have h00 := congrFun (congrFun hA 0) 0
    have h01 := congrFun (congrFun hA 0) 1
    have h10 := congrFun (congrFun hA 1) 0
    have h11 := congrFun (congrFun hA 1) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h01 h10 h11
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J] <;> linarith
    · rw [Matrix.det_fin_two]
      have : A 0 0 = 0 := by linarith
      have : A 1 1 = 0 := by linarith
      simp_all
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> [exact h.ne'; exact h.ne]
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr h
      · exact Or.inl h
