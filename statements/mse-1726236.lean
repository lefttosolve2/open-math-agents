import Mathlib

/-!
# How close are we to knowing the rate of convergence to $0$ of $\prod_{p\le x}(1-1/p)^{-1}-e^\gamma\log x $?

Source: https://math.stackexchange.com/questions/1726236/how-close-are-we-to-knowing-the-rate-of-convergence-to-0-of-prod-p-le-x1
Credit: @brennanmceachran

The question asks whether the normalized error has a finite, strictly negative limit inferior.
-/

namespace OMA.S_mse_1726236

noncomputable def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

noncomputable def normalizedError (x : ℝ) : ℝ :=
  Real.sqrt x / (Real.log (Real.log (Real.log x))) ^ 2 *
    (mertensProduct x - Real.exp Real.eulerMascheroniConstant * Real.log x)

noncomputable def lowerLimit : EReal :=
  Filter.liminf (fun x : ℝ => (normalizedError x : EReal)) Filter.atTop

theorem main : (⊥ : EReal) < lowerLimit ∧ lowerLimit < 0 := by
  sorry

end OMA.S_mse_1726236

