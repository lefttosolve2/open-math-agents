import OMAStatements.S_mse_450930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_450930.main := by
  intro n hn
  have ev : ∀ k : ℕ, 2 < k → k % 2 = 0 → ¬ k.Prime := fun k hk he hp => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  by_cases h : n % 2 = 0
  · exact ⟨4, n - 4, by norm_num, by norm_num, by omega, ev _ (by omega) (by omega), by omega⟩
  · exact ⟨9, n - 9, by norm_num, by norm_num, by omega, ev _ (by omega) (by omega), by omega⟩
