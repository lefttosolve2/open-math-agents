import OMAStatements.S_oeis_a117078
import Mathlib

/-!
Reduction of oeis-a117078: split the log/gap ↔ {2,3,7} biconditional into both directions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a117078_R1

open OMA.S_oeis_a117078

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Real.log (prime n) < Real.sqrt ((prime (n + 1) : ℝ) - prime n) →
      prime n = 2 ∨ prime n = 3 ∨ prime n = 7

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    prime n = 2 ∨ prime n = 3 ∨ prime n = 7 →
      Real.log (prime n) < Real.sqrt ((prime (n + 1) : ℝ) - prime n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117078.main := by
  intro hfwd hrev n hn
  constructor
  · exact hfwd n hn
  · exact hrev n hn

end OMA.R_oeis_a117078_R1
