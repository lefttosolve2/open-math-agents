import OMAStatements.S_oeis_a359199
import Mathlib

/-!
Reduction of oeis-a359199: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a359199_R1

open OMA.S_oeis_a359199

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, ∃ e : Fin 4 → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∑ i : Fin 4, e i * (Nat.nth Nat.Prime (k + i) : ℤ) = 2 * n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, ∃ e : Fin 4 → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∑ i : Fin 4, e i * (Nat.nth Nat.Prime (k + i) : ℤ) = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359199.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a359199_R1
