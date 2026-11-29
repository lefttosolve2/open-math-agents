import OMAStatements.S_oeis_a285320
import Mathlib

/-!
Reduction of oeis-a285320: finite window vs open tail for A048675 termination.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a285320_R1

open OMA.S_oeis_a285320

def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → ∃ k : ℕ, f^[k] n = 0 ∨ ¬ Squarefree (f^[k] n)
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ k : ℕ, f^[k] n = 0 ∨ ¬ Squarefree (f^[k] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285320.main := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a285320_R1
