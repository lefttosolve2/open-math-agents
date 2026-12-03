import OMAStatements.S_oeis_a002091
import Mathlib

namespace OMA.R_oeis_a002091_R1

def H1 : Prop :=
  ∀ k : ℕ, Odd k → 5 < k → k ≤ 401 → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q)

def H2 : Prop :=
  ∀ k : ℕ, 401 < k → Odd k → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002091.main := by
  intro h1 h2 k hodd hgt
  by_cases hb : k ≤ 401
  · exact h1 k hodd hgt hb
  · exact h2 k (by omega) hodd

end OMA.R_oeis_a002091_R1
