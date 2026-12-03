import OMAStatements.S_mo_316298
import Mathlib

namespace OMA.R_mo_316298_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 180 → (∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2))

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → (∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_316298.main := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 180
  · exact h1 n hn hb
  · exact h2 n (by omega)

end OMA.R_mo_316298_R1
