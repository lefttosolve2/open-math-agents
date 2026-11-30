import OMAStatements.S_oeis_a282901
import Mathlib

/-!
Reduction of oeis-a282901: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a282901_R1

open OMA.S_oeis_a282901

def H1 : Prop := ∀ n : ℕ, Even n → ∀ a : Fin (2 * n + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) a → Function.Injective a → inversionCount a ≤ n

def H2 : Prop := ∀ n : ℕ, Odd n → ∀ a : Fin (2 * n + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) a → Function.Injective a → inversionCount a ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282901.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a282901_R1
