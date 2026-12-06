import OMAStatements.S_mse_1524109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1524109.main := by
  intro n A hn h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  · funext i
    show ∑ j, A i j * 1 = 0
    simp only [mul_one]
    exact h i
