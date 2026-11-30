import OMAStatements.S_oeis_a095811
import Mathlib

/-!
Reduction of oeis-a095811: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a095811_R1

open OMA.S_oeis_a095811

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 30 → Even n → IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = n} (vals.getD (n - 1) 0)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 30 → Odd n → IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = n} (vals.getD (n - 1) 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095811.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a095811_R1
