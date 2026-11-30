import OMAStatements.S_oeis_a334147
import Mathlib

/-!
Reduction of oeis-a334147: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a334147_R1

open OMA.S_oeis_a334147

def H1 : Prop := ∀ n : ℕ, Even n → (∃! t : ℕ × ℤ × ℤ, (n : ℤ) = (t.1 : ℤ) ^ 4 + t.2.1 * (2 * t.2.1 + 1) +
    t.2.2 * (3 * t.2.2 + 1)) → n ≤ 1277405

def H2 : Prop := ∀ n : ℕ, Odd n → (∃! t : ℕ × ℤ × ℤ, (n : ℤ) = (t.1 : ℤ) ^ 4 + t.2.1 * (2 * t.2.1 + 1) +
    t.2.2 * (3 * t.2.2 + 1)) → n ≤ 1277405

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334147.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a334147_R1
