import OMAStatements.S_oeis_a402181
import Mathlib

/-!
Reduction of oeis-a402181: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a402181_R1

open OMA.S_oeis_a402181

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → Nat.nth P (n - 1) = Nat.nth Q (n + 4)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → Nat.nth P (n - 1) = Nat.nth Q (n + 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402181.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a402181_R1
