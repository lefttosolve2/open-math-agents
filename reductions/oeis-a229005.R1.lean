import OMAStatements.S_oeis_a229005
import Mathlib

/-!
Reduction of oeis-a229005: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a229005_R1

open OMA.S_oeis_a229005

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 4 → Even n → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1),
      (2 * Int.natAbs (((σ k : ℕ) : ℤ) ^ 2 - ((σ (k + 1) : ℕ) : ℤ) ^ 2) + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 4 → Odd n → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1),
      (2 * Int.natAbs (((σ k : ℕ) : ℤ) ^ 2 - ((σ (k + 1) : ℕ) : ℤ) ^ 2) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229005.main := by
  intro he ho n h0 h1 h2
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h
  · exact ho n h0 h1 h2 h

end OMA.R_oeis_a229005_R1
