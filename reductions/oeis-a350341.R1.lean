import OMAStatements.S_oeis_a350341
import Mathlib

/-!
Reduction of oeis-a350341: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a350341_R1

open OMA.S_oeis_a350341

def H1 : Prop := ∀ n : ℕ, Even n → ∀ m m' : ℕ, isLeast n m → isLeast (n + 1) m' → Nat.minFac m' ≥ Nat.minFac m

def H2 : Prop := ∀ n : ℕ, Odd n → ∀ m m' : ℕ, isLeast n m → isLeast (n + 1) m' → Nat.minFac m' ≥ Nat.minFac m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350341.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a350341_R1
