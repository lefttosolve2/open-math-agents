import OMAStatements.S_mse_1035983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1035983.main := by
  intro n m hm
  have term : ∀ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ((n.choose k : ℤ) * ((n - k).choose (m - k) : ℤ)) =
      (n.choose m : ℤ) * ((-1) ^ k * (m.choose k : ℤ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := Nat.choose_mul (n := n) (k := m) (s := k) (by omega)
    have h' : (n.choose k : ℤ) * ((n - k).choose (m - k) : ℤ) = (n.choose m : ℤ) * (m.choose k : ℤ) := by
      exact_mod_cast h.symm
    rw [h']
    ring
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum, Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]
