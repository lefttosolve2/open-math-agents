import OMAStatements.S_oeis_a076427
import Mathlib

/-!
Reduction of oeis-a076427: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a076427_R1

open OMA.S_oeis_a076427

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → {uv : ℕ × ℕ | IsPerfectPower uv.1 ∧ IsPerfectPower uv.2 ∧ uv.1 = uv.2 + n}.Finite

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → {uv : ℕ × ℕ | IsPerfectPower uv.1 ∧ IsPerfectPower uv.2 ∧ uv.1 = uv.2 + n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076427.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a076427_R1
