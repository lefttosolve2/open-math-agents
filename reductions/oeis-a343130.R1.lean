import OMAStatements.S_oeis_a343130
import Mathlib

/-!
Reduction of oeis-a343130: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a343130_R1

open OMA.S_oeis_a343130

def H1 : Prop := ∀ n : ℕ, 5 < n → Even n → ∃ σ : Equiv.Perm (Fin n), (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 1) ∧
    ∃ p : ℕ, p.Prime ∧ ∏ k : Fin n, (k.val + 1) ^ ((σ k).val + 1) = (p - 1) ^ 3

def H2 : Prop := ∀ n : ℕ, 5 < n → Odd n → ∃ σ : Equiv.Perm (Fin n), (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 1) ∧
    ∃ p : ℕ, p.Prime ∧ ∏ k : Fin n, (k.val + 1) ^ ((σ k).val + 1) = (p - 1) ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343130.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a343130_R1
