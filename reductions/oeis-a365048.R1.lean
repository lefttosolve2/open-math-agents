import OMAStatements.S_oeis_a365048
import Mathlib

/-!
Reduction of oeis-a365048: split odd-prime hailstone reach-3 by the
mod-6 branch of the map.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a365048_R1

open OMA.S_oeis_a365048

def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → (p + 1) % 6 = 0 → ∃ k : ℕ, step^[k] p = 3

def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → (p + 1) % 6 ≠ 0 → ∃ k : ℕ, step^[k] p = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365048.main := by
  intro h0 h1 p hp h2
  by_cases h : (p + 1) % 6 = 0
  · exact h0 p hp h2 h
  · exact h1 p hp h2 h

end OMA.R_oeis_a365048_R1
