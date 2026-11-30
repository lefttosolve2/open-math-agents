import OMAStatements.S_oeis_a327701
import Mathlib

/-!
Reduction of oeis-a327701: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a327701_R1

open OMA.S_oeis_a327701

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (IsGreatest (Set.range (b n)) (n - 1) ↔
      (n - 1 = 1 ∨ (Nat.Prime (n - 1) ∧ Odd (n - 1))))

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → (IsGreatest (Set.range (b n)) (n - 1) ↔
      (n - 1 = 1 ∨ (Nat.Prime (n - 1) ∧ Odd (n - 1))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327701.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a327701_R1
