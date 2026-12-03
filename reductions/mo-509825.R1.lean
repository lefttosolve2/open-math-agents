import OMAStatements.S_mo_509825
import Mathlib

namespace OMA.R_mo_509825_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 200 → (∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → (∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_mo_509825.main := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 200
  · exact h1 n hn hb
  · exact h2 n (by omega)

end OMA.R_mo_509825_R1
