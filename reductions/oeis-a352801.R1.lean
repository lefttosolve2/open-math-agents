import OMAStatements.S_oeis_a352801
import Mathlib

/-!
Reduction of oeis-a352801: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a352801_R1

open OMA.S_oeis_a352801

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∀ m : ℕ,
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∀ m : ℕ,
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352801.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a352801_R1
