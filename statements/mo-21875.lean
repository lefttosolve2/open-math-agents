import Mathlib

/-!
# Multiplication of extremal weight vectors

Shizhuo Zhang, MathOverflow, with the weight-space argument of Peter Tingley.
https://mathoverflow.net/questions/21875

Use weight bases for the restrictions to the Cartan algebra. A real additive
height strictly exposes the chosen basis weight in each factor. For Weyl
translates of highest weights one transports the height by the inverse
Weyl element. The nonzero vectors of the sum weight are exactly the unit
multiples of the tensor of the two chosen vectors.
-/

namespace OMA.S_mo_21875

open scoped TensorProduct

theorem main :
    ∀ {H M N ι κ : Type} [LieRing H] [LieAlgebra ℂ H]
    [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
    [AddCommGroup N] [Module ℂ N] [LieRingModule H N] [LieModule ℂ H N]
    (b : Module.Basis ι ℂ M) (c : Module.Basis κ ℂ N)
    (μ : ι → Module.Dual ℂ H) (ν : κ → Module.Dual ℂ H)
    (hb : ∀ i h, ⁅h, b i⁆ = μ i h • b i)
    (hc : ∀ j h, ⁅h, c j⁆ = ν j h • c j)
    (height : Module.Dual ℂ H →+ ℝ) (i₀ : ι) (j₀ : κ)
    (hi : ∀ i ≠ i₀, height (μ i) < height (μ i₀))
    (hj : ∀ j ≠ j₀, height (ν j) < height (ν j₀))
    (z : M ⊗[ℂ] N),
    (z ≠ 0 ∧ ∀ h, ⁅h, z⁆ = (μ i₀ + ν j₀) h • z) ↔
      ∃ u : ℂˣ, z = (u : ℂ) • (b i₀ ⊗ₜ[ℂ] c j₀) := by
  sorry

end OMA.S_mo_21875
