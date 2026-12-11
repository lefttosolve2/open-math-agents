import OMAReductions.R_oeis_a082607_R1
import Mathlib
namespace OMA.R_oeis_a082607_R1_H1_R1

open OMA.S_oeis_a082607
def H1 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → Function.Injective a
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∀ n : ℕ, InA008784 (a n)
theorem main : H1 → H2 → OMA.R_oeis_a082607_R1.H1 := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩
end OMA.R_oeis_a082607_R1_H1_R1
