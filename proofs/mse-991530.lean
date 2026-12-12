import OMAStatements.S_mse_991530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_991530.main := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  push_cast
  exact hn
