import OMAReductions.R_oeis_a064796_R1
import Mathlib

/-! Split at the least n at or above 3. -/

namespace OMA.R_oeis_a064796_R1_H2_R1

open OMA.S_oeis_a064796

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n = 3 → ∀ m ∈ {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
        m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)}, m ≤ f n
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 3 → ∀ m ∈ {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
        m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)}, m ≤ f n
theorem main : H1 → H2 → OMA.R_oeis_a064796_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 3
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a064796_R1_H2_R1
