import OMAStatements.S_mo_139299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  let t : ℝ := Real.sqrt (1/2 : ℝ)
  have ht : t ^ 2 = 1/2 := by
    dsimp [t]
    exact Real.sq_sqrt (by norm_num)
  refine ⟨t, ?_, ?_⟩
  · linarith
  · intro x y hxy
    have hsq : 0 ≤ (x-y)^2 := sq_nonneg _
    nlinarith
