import OMAStatements.S_oeis_a229082
import Mathlib

/-!
Reduction of oeis-a229082: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a229082_R1

open OMA.S_oeis_a229082

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 4 → Even n → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1), (2 * ((σ k : ℕ) ^ 2 + (σ (k + 1) : ℕ)) + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 4 → Odd n → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1), (2 * ((σ k : ℕ) ^ 2 + (σ (k + 1) : ℕ)) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229082.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a229082_R1
