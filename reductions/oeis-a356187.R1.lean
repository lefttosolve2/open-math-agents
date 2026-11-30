import OMAStatements.S_oeis_a356187
import Mathlib

/-!
Reduction of oeis-a356187: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a356187_R1

open OMA.S_oeis_a356187

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 4 → n ≠ 5 → Even n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, ((k.val + 1) * ((σ k).val + 1) + 1).Prime) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1) + 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 4 → n ≠ 5 → Odd n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, ((k.val + 1) * ((σ k).val + 1) + 1).Prime) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1) + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356187.main := by
  intro he ho n h0 h1 h2 h3
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h3 h
  · exact ho n h0 h1 h2 h3 h

end OMA.R_oeis_a356187_R1
