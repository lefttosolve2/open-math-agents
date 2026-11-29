import OMAStatements.S_oeis_a224612
import Mathlib

namespace OMA.R_oeis_a224612_R1

open OMA.S_oeis_a224612

/-- Every prime p admits some j ≥ 1 making the chain prime. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → ∃ j : ℕ, 1 ≤ j ∧ Good p j

/-- prime(n) = Nat.nth Nat.Prime (n-1) is prime for every n ≥ 1. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Nat.Prime (Nat.nth Nat.Prime (n - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224612.main := by
  intro h1 h2 n hn
  exact h1 _ (h2 n hn)

end OMA.R_oeis_a224612_R1
