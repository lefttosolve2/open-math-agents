import OMAStatements.S_oeis_a212320
import Mathlib

/-!
Reduction of oeis-a212320: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a212320_R1

open OMA.S_oeis_a212320

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ¬ Set.InjOn (fun k : ℕ => k.factorial % pr n) (Set.Ioo 1 (pr n))

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ¬ Set.InjOn (fun k : ℕ => k.factorial % pr n) (Set.Ioo 1 (pr n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212320.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a212320_R1
