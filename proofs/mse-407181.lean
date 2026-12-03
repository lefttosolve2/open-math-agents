import OMAStatements.S_mse_407181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_407181.main := by
  intro a
  have h : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
    have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h3 with h | h | h <;> simp [pow_two, Int.mul_emod, h]
  refine ⟨a ^ 2 / 3, ?_⟩
  generalize a ^ 2 = s at h ⊢
  omega
