import OMAStatements.S_mo_438471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h11 h01
    have a00 : A 0 0 = 0 := by linarith
    have a11 : A 1 1 = 0 := by linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J, a00, a11, h01]
    · rw [Matrix.det_fin_two, a00, a11, h01]
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · right; exact h
      · left; exact h
