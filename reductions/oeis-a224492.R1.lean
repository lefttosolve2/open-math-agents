import OMAStatements.S_oeis_a224492
import Mathlib

namespace OMA.R_oeis_a224492_R1

open OMA.S_oeis_a224492

/-- For every prime p some k ≥ 1 makes the four-step chain from p all prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧
    (step k p).Prime ∧ (step k (step k p)).Prime ∧
    (step k (step k (step k p))).Prime ∧
    (step k (step k (step k (step k p)))).Prime

/-- Every value of Nat.nth Nat.Prime is prime. -/
def H2 : Prop := ∀ m : ℕ, (Nat.nth Nat.Prime m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224492.main := by
  intro h1 h2 n _
  exact h1 _ (h2 (n - 1))

end OMA.R_oeis_a224492_R1
