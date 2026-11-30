import OMAStatements.S_oeis_a389880
import Mathlib

/-!
Reduction of oeis-a389880: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a389880_R1

open OMA.S_oeis_a389880

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 5 → n ≠ 7 → Even n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, Practical ((k.val + 1) * ((σ k).val + 1))) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 5 → n ≠ 7 → Odd n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, Practical ((k.val + 1) * ((σ k).val + 1))) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389880.main := by
  intro he ho n h0 h1 h2 h3
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h3 h
  · exact ho n h0 h1 h2 h3 h

end OMA.R_oeis_a389880_R1
