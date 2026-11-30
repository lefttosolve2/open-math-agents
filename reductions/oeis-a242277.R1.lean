import OMAStatements.S_oeis_a242277
import Mathlib

/-!
Reduction of oeis-a242277: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242277_R1

open OMA.S_oeis_a242277

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ g k : ℕ, 0 < k ∧ g = ∑ i ∈ Finset.Icc 1 k, pr i ∧ g < pr n ∧
    orderOf ((g : ℕ) : ZMod (pr n)) = pr n - 1

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ g k : ℕ, 0 < k ∧ g = ∑ i ∈ Finset.Icc 1 k, pr i ∧ g < pr n ∧
    orderOf ((g : ℕ) : ZMod (pr n)) = pr n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242277.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a242277_R1
