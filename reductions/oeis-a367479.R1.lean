import OMAStatements.S_oeis_a367479
import Mathlib

/-!
Reduction of oeis-a367479: split prime hailstone reach-2 by the
mod-6 branch of the map.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a367479_R1

open OMA.S_oeis_a367479

def H1 : Prop := ∀ P : ℕ, P.Prime → P % 6 = 5 → ∃ k : ℕ, step^[k] P = 2

def H2 : Prop := ∀ P : ℕ, P.Prime → P % 6 ≠ 5 → ∃ k : ℕ, step^[k] P = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367479.main := by
  intro h5 hOther P hP
  by_cases h : P % 6 = 5
  · exact h5 P hP h
  · exact hOther P hP h

end OMA.R_oeis_a367479_R1
