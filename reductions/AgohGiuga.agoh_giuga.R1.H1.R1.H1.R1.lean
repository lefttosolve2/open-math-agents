import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H1_R1
import Mathlib

/-! Split the forward direction at the least admissible n. -/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1_H1_R1

open AgohGiuga

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 →
        (∃ k : ℤ, let B := bernoulli' (n - 1); n * B.num + B.den = k * n ^ 2) →
          n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 →
        (∃ k : ℤ, let B := bernoulli' (n - 1); n * B.num + B.den = k * n ^ 2) →
          n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ)
theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H1 := by
  intro hA hB n h2
  by_cases h : n = 2
  · exact hA n h2 h
  · exact hB n h2 h
end OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1_H1_R1
