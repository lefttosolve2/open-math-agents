import OMAStatements.S_mse_934050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_934050.main := by
  intro a x m n _ hn h1 _
  obtain ⟨k, hk⟩ := h1
  refine ⟨-k, x ^ (n - 1), ?_⟩
  have e : x ^ (n - 1) * x = x ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  linear_combination e + hk
