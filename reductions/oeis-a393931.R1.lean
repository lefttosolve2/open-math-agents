import OMAStatements.S_oeis_a393931
import Mathlib

/-!
Reduction of oeis-a393931: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a393931_R1

open OMA.S_oeis_a393931

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → ∀ k : ℕ,
    IsLeast {j : ℕ | 0 < j ∧ (integralPoints j).ncard = n} k → ¬ k.Prime

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ∀ k : ℕ,
    IsLeast {j : ℕ | 0 < j ∧ (integralPoints j).ncard = n} k → ¬ k.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393931.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a393931_R1
