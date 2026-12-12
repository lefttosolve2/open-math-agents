import OMAReductions.R_Erdos835_johnson_chromaticNumber_R1
import Mathlib

/-! Split at the least k with k+1 composite. -/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R1_H1_R1

open Finset SimpleGraph
open scoped Nat SimpleGraph

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → (k + 1).Composite → k = 3 → k + 2 ≤ χ(J(2 * k, k))
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → (k + 1).Composite → k ≠ 3 → k + 2 ≤ χ(J(2 * k, k))
theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R1.H1 := by
  intro hA hB k h3 hc
  by_cases h : k = 3
  · exact hA k h3 hc h
  · exact hB k h3 hc h
end OMA.R_Erdos835_johnson_chromaticNumber_R1_H1_R1
