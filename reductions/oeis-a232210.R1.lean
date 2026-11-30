import OMAStatements.S_oeis_a232210
import Mathlib

/-!
Reduction of oeis-a232210: split existence of concatenating-3s prime by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a232210_R1

open OMA.S_oeis_a232210

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n → ∃ k : ℕ, 1 ≤ k ∧ (append3 (Nat.nth Nat.Prime (n - 1)) k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ (append3 (Nat.nth Nat.Prime (n - 1)) k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232210.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a232210_R1
