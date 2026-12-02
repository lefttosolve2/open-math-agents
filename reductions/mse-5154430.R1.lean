import OMAStatements.S_mse_5154430
import Mathlib

namespace OMA.R_mse_5154430_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 → n ≤ 200 → (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n ≠ 5 → (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_mse_5154430.main := by
  intro h1 h2 n hn hne5
  by_cases hb : n ≤ 200
  · exact h1 n hn hne5 hb
  · exact h2 n (by omega) hne5

end OMA.R_mse_5154430_R1
