import OMAStatements.S_oeis_a088104
import Mathlib

/-!
Reduction of oeis-a088104: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a088104_R1

open OMA.S_oeis_a088104

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
    (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
    (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088104.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a088104_R1
