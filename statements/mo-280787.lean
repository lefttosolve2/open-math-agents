import Mathlib

/-!
# The added-mass torque in two dimensions

MathOverflow 280787, https://mathoverflow.net/questions/280787.
For fixed spatial velocity, rotate the body axes by θ. The two principal
added masses define the quadratic added kinetic energy in those axes.
Its angular generalized force is the Munk moment in the question.
-/

namespace OMA.S_mo_280787

noncomputable def bodyX (u v θ : ℝ) : ℝ := u * Real.cos θ + v * Real.sin θ

noncomputable def bodyY (u v θ : ℝ) : ℝ := v * Real.cos θ - u * Real.sin θ

noncomputable def addedEnergy (m₁ m₂ u v θ : ℝ) : ℝ :=
  (m₁ * bodyX u v θ ^ 2 + m₂ * bodyY u v θ ^ 2) / 2

theorem main : ∀ (m₁ m₂ u v θ : ℝ),
    HasDerivAt (addedEnergy m₁ m₂ u v)
      ((m₁ - m₂) * bodyX u v θ * bodyY u v θ) θ := by
  sorry

end OMA.S_mo_280787
