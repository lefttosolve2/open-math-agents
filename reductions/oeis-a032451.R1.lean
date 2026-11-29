import OMAStatements.S_oeis_a032451
import Mathlib

/-!
Reduction of oeis-a032451: Catalan–Dickson aliquot boundedness, window vs tail.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a032451_R1

open OMA.S_oeis_a032451

def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032451.main := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a032451_R1