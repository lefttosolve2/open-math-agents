import OMAReductions.R_oeis_a161942_R1
import Mathlib

/-!
Reduction of oeis-a161942.R1.H1: window vs tail for odd abundant non-squares.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a161942_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 10000 → Odd m → ¬ IsSquare m → 2 * m ≤ σ 1 m → ∃ k, a^[k] m < m

def H2 : Prop :=
  ∀ m : ℕ, 10000 < m → Odd m → ¬ IsSquare m → 2 * m ≤ σ 1 m → ∃ k, a^[k] m < m

theorem main : H1 → H2 → OMA.R_oeis_a161942_R1.H1 := by
  intro h1 h2 m hm1 hOdd hSq hAb
  by_cases h : m ≤ 10000
  · exact h1 m hm1 h hOdd hSq hAb
  · exact h2 m (by omega) hOdd hSq hAb

end OMA.R_oeis_a161942_R1_H1_R1
