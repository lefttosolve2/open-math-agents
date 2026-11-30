import OMAStatements.S_oeis_a352813
import Mathlib

/-!
Reduction of oeis-a352813: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a352813_R1

open OMA.S_oeis_a352813

def H1 : Prop := ∀ n : ℕ, Even n → sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ S.card = n ∧ d = diff (2 * n) S} =
      sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ d = diff (2 * n) S}

def H2 : Prop := ∀ n : ℕ, Odd n → sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ S.card = n ∧ d = diff (2 * n) S} =
      sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ d = diff (2 * n) S}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352813.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a352813_R1
