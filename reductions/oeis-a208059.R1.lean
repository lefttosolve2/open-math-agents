import OMAStatements.S_oeis_a208059
import Mathlib

/-!
Reduction of oeis-a208059: finite window vs open tail for digit-trail subtraction.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a208059_R1

open OMA.S_oeis_a208059

def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → ∃ k : ℕ, (state n k).1 = 0
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ k : ℕ, (state n k).1 = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208059.main := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a208059_R1
