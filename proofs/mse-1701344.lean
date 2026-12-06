import OMAStatements.S_mse_1701344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1701344.main := by
  intro a b c hcb hba
  rw [Nat.choose_mul hcb, Nat.choose_symm (by omega : c ≤ a)]
  congr 1
  rw [← Nat.choose_symm (by omega : a - b ≤ a - c)]
  congr 1
  omega
