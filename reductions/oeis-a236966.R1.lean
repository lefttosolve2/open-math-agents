import OMAStatements.S_oeis_a236966
import Mathlib

/-!
Reduction of oeis-a236966: split the Mersenne-primitive-root claim by residue of p mod 4.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236966_R1

open OMA.S_oeis_a236966

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p % 4 = 1 →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (2 ^ q - 1) p

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p % 4 ≠ 1 →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (2 ^ q - 1) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236966.main := by
  intro h1 h2 p hp hp3
  by_cases h : p % 4 = 1
  · exact h1 p hp hp3 h
  · exact h2 p hp hp3 h

end OMA.R_oeis_a236966_R1
