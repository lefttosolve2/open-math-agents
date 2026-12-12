import OMAStatements.S_mse_3240027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3240027.main := by
  intro r n
  calc ∑ k ∈ Finset.range (n + 1), (r + k).choose r
      = ∑ k ∈ Finset.range (n + 1), (k + r).choose r :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm r k]
    _ = (n + r + 1).choose (r + 1) := Nat.sum_range_add_choose n r
    _ = (r + n + 1).choose (r + 1) := by rw [Nat.add_comm n r]
