import OMAReductions.R_oeis_a338566_R1
import Mathlib
namespace OMA.R_oeis_a338566_R1_H2_R1

open OMA.S_oeis_a338566
def H1 : Prop := ∀ p : ℕ, p ∈ ({5, 11, 19, 29, 43, 47, 283} : Set ℕ) → p.Prime
def H2 : Prop := ∀ p : ℕ, p ∈ ({5, 11, 19, 29, 43, 47, 283} : Set ℕ) → ((p * nextPrime p) % nextPrime (nextPrime p)).Prime
theorem main : H1 → H2 → OMA.R_oeis_a338566_R1.H2 := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, h2 p hp⟩
end OMA.R_oeis_a338566_R1_H2_R1
