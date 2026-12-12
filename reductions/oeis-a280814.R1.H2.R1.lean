import OMAReductions.R_oeis_a280814_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a280814_R1_H2_R1

open OMA.S_oeis_a280814

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {c : ℕ | ∃ σ : Equiv.Perm (Fin n), c = sq n σ}, m ≤ (⌊((n : ℝ) + (n % 2 : ℕ) + ((n : ℝ) + 1 / 2) * Real.sqrt 2) / 4⌋₊)
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {c : ℕ | ∃ σ : Equiv.Perm (Fin n), c = sq n σ}, m ≤ (⌊((n : ℝ) + (n % 2 : ℕ) + ((n : ℝ) + 1 / 2) * Real.sqrt 2) / 4⌋₊)
theorem main : H1 → H2 → OMA.R_oeis_a280814_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a280814_R1_H2_R1
