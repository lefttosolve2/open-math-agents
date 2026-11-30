import OMAStatements.S_oeis_a375567
import Mathlib

/-!
Reduction of oeis-a375567: split the infinite-comma-sequence characterization
into the two directions of the biconditional.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a375567_R1

open OMA.S_oeis_a375567

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsInfinite n → (n = 1 ∨ (leadDigit n = 1 ∧ n % 10 = 0))

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n = 1 ∨ (leadDigit n = 1 ∧ n % 10 = 0)) → IsInfinite n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375567.main := by
  intro h1 h2 n hn
  constructor
  · exact h1 n hn
  · exact h2 n hn

end OMA.R_oeis_a375567_R1
