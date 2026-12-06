import OMAStatements.S_mo_362150
import Mathlib

/-! The two sets are the intervals `[-1, 1]` and `[-1/2, 1/2]`, of lengths `2` and `1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have e1 : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by
    ext x
    rw [Set.mem_ofPred, Set.mem_Icc]
    exact abs_le
  have e2 : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-(1 / 2)) (1 / 2) := by
    ext x
    rw [Set.mem_ofPred, Set.mem_Icc, abs_le]
    constructor
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨?_, ?_⟩
  · rw [e1, Real.volume_Icc]
    norm_num
  · rw [e2, Real.volume_Icc]
    norm_num
