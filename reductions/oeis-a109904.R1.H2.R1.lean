import OMAReductions.R_oeis_a109904_R1
import Mathlib

/-! Split at the least prime at or above 5. -/

namespace OMA.R_oeis_a109904_R1_H2_R1
def H1 : Prop := ∀ m : ℕ, m.Prime → 5 ≤ m → m = 5 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ m / 2 ∧ (k * (m - k) + 1).Prime
def H2 : Prop := ∀ m : ℕ, m.Prime → 5 ≤ m → m ≠ 5 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ m / 2 ∧ (k * (m - k) + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a109904_R1.H2 := by
  intro h1 h2 m hp h5
  by_cases h : m = 5
  · exact h1 m hp h5 h
  · exact h2 m hp h5 h
end OMA.R_oeis_a109904_R1_H2_R1
