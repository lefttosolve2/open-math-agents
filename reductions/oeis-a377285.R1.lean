import OMAStatements.S_oeis_a377285
import Mathlib

/-!
Reduction of oeis-a377285: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a377285_R1

open OMA.S_oeis_a377285

def H1 : Prop := ∀ n : ℕ, 12 < n → Even n → ∀ k : ℕ, (Δ^[n] (fun m => (q m : ℤ))) k ≠ 0

def H2 : Prop := ∀ n : ℕ, 12 < n → Odd n → ∀ k : ℕ, (Δ^[n] (fun m => (q m : ℤ))) k ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377285.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a377285_R1
