import OMAStatements.S_oeis_a240167
import Mathlib

/-!
Reduction of oeis-a240167: split cousin-prime digit existence by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a240167_R1

open OMA.S_oeis_a240167

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ p : ℕ, IsCousinPairWithDigits n p

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ p : ℕ, IsCousinPairWithDigits n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240167.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a240167_R1
