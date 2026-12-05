import OMAStatements.S_mse_1970903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1970903.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have h1 : k ≤ n + 4 := by
      by_contra hc
      have hc' : n + 5 ≤ k := by omega
      have := Nat.mul_le_mul hc' hc'
      nlinarith
    rcases Nat.lt_or_ge k (n + 4) with h2 | h2
    · have h3 : k ≤ n + 3 := by omega
      have := Nat.mul_le_mul h3 h3
      have hn2 : n ≤ 2 := by nlinarith
      have hk5 : k ≤ 5 := by omega
      interval_cases n <;> interval_cases k <;> omega
    · have hk4 : k = n + 4 := by omega
      subst hk4
      have e : (n + 4) * (n + 4) = n ^ 2 + 8 * n + 16 := by ring
      omega
  · rintro rfl
    exact ⟨19, by norm_num⟩
