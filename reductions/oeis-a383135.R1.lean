import OMAStatements.S_oeis_a383135
import Mathlib

/-!
Reduction of oeis-a383135: split termination of the A380891 map by parity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a383135_R1

open OMA.S_oeis_a383135

/-- Even starts. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → Even x → ∃ k : ℕ, f^[k] x = 1

/-- Odd starts. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → Odd x → ∃ k : ℕ, f^[k] x = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383135.main := by
  intro hEven hOdd x hx
  rcases Nat.even_or_odd x with he | ho
  · exact hEven x hx he
  · exact hOdd x hx ho

end OMA.R_oeis_a383135_R1
