import OMAStatements.S_mse_231437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_231437.main := by
  intro p hp h3
  have h2 : p % 2 ≠ 0 := fun h => by have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h); omega
  have h3' : p % 3 ≠ 0 := fun h => by have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
  have hc : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  have hs : p ^ 2 % 12 = 1 := by
    rw [Nat.pow_mod]
    rcases hc with h | h | h | h <;> simp [h]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize p ^ 2 = x at *
  omega
