import OMAReductions.R_mo_128912_R1

/-! The explicit geodesic exclusion bound establishes the sparse branch.
The remaining subcritical intensities use a finite-volume differential
inequality for the probability of an arm from the origin. -/

open OMA.S_mo_128912
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H2_R1

def H1 : Prop := ∀ lam : ℝ≥0, 3*(lam:ℝ)*Real.pi < 4 → neighborMomentProperty lam

def H2 : Prop := ∀ lam : ℝ≥0, 4 ≤ 3*(lam:ℝ)*Real.pi →
  (lam:ℝ≥0∞) < criticalIntensity → neighborMomentProperty lam

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H2 := by
  intro hsparse hsharp lam _ hsub
  by_cases h : 3*(lam:ℝ)*Real.pi < 4
  · exact hsparse lam h
  · exact hsharp lam (le_of_not_gt h) hsub

end OMA.R_mo_128912_R1_H2_R1
