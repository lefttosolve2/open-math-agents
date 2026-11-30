import OMAStatements.S_oeis_a240087
import Mathlib

/-!
Reduction of oeis-a240087: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a240087_R1

open OMA.S_oeis_a240087

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ d : ℕ, 0 < d ∧ (pr n + d).Prime ∧ (pr n + 2 * d).Prime ∧
    ¬ (pr n - d).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ d : ℕ, 0 < d ∧ (pr n + d).Prime ∧ (pr n + 2 * d).Prime ∧
    ¬ (pr n - d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240087.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a240087_R1
