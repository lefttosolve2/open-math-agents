import OMAStatements.S_oeis_a073659
import Mathlib

/-!
Reduction of oeis-a073659: split existence of the greedy sequence from
surjectivity onto the positive even numbers.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a073659_R1

open OMA.S_oeis_a073659

def H1 : Prop := ∃ a : ℕ → ℕ, IsGreedy a

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073659.main := by
  intro ⟨a, ha⟩ h2
  exact ⟨a, ha, h2 a ha⟩

end OMA.R_oeis_a073659_R1
