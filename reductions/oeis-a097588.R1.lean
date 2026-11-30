import OMAStatements.S_oeis_a097588
import Mathlib

/-!
Reduction of oeis-a097588: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a097588_R1

open OMA.S_oeis_a097588

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧
    m < primorial (Nat.nth Nat.Prime (n - 1)) ∧
      (primorial (Nat.nth Nat.Prime (n - 1)) - m).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧
    m < primorial (Nat.nth Nat.Prime (n - 1)) ∧
      (primorial (Nat.nth Nat.Prime (n - 1)) - m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097588.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a097588_R1
