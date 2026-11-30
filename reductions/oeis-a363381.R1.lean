import OMAStatements.S_oeis_a363381
import Mathlib

/-!
Reduction of oeis-a363381: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a363381_R1

open OMA.S_oeis_a363381

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → 3 ≤ n → (Nat.Prime n ↔ ∃ P : Finset Cell,
      IsPattern n P ∧ ∀ Q : Finset Cell, IsPattern n Q → Congruent P Q)

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → 3 ≤ n → (Nat.Prime n ↔ ∃ P : Finset Cell,
      IsPattern n P ∧ ∀ Q : Finset Cell, IsPattern n Q → Congruent P Q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363381.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a363381_R1
