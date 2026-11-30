import OMAStatements.S_oeis_a242483
import Mathlib

/-!
Reduction of oeis-a242483: split the A242481 complement biconditional into
the two implications.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242483_R1

open OMA.S_oeis_a242483

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → v n = 1 → ¬ (n = 1 ∨ v n = 2)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (n = 1 ∨ v n = 2) → v n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242483.main := by
  intro h1 h2 n hn
  constructor
  · exact h1 n hn
  · exact h2 n hn

end OMA.R_oeis_a242483_R1
