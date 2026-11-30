import OMAStatements.S_oeis_a290491
import Mathlib

/-!
Reduction of oeis-a290491: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a290491_R1

open OMA.S_oeis_a290491

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({4, 10, 18, 28, 39, 49, 98, 142, 163, 184, 208, 320, 382, 408, 814, 910, 1414,
        2139, 2674, 3188, 3213, 4230, 6279, 25482} : Finset ℕ)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({4, 10, 18, 28, 39, 49, 98, 142, 163, 184, 208, 320, 382, 408, 814, 910, 1414,
        2139, 2674, 3188, 3213, 4230, 6279, 25482} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290491.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a290491_R1
