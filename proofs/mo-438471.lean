import OMAStatements.S_mo_438471
open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  constructor
  · intro A h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h11 h10
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J] <;> linarith
    · have hz0 : A 0 0 = 0 := by linarith
      have hz1 : A 1 1 = 0 := by linarith
      simp [Matrix.det_fin_two, hz0, hz1, h10, sq]
  refine ⟨isConnected_Ioi, isConnected_Iio, ?_⟩
  ext t
  simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; rcases lt_or_gt_of_ne h with h | h <;> tauto