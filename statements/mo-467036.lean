import Mathlib

/-!
# Kernel of a Fredholm operator with a perturbation parameter

https://mathoverflow.net/questions/467036

The answer reduces the Floer exercise to the following linear algebra result.
For a linearization B with finite-dimensional kernel and cokernel, adjoining
any perturbation map C gives the operator (v, w) ↦ B v + C w. Its kernel
is infinite-dimensional exactly when the perturbation space is.
-/

namespace OMA.S_mo_467036

theorem main : ∀ {𝕜 V W U : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup U] [Module 𝕜 U]
    (B : V →ₗ[𝕜] U) (C : W →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker B)]
    [FiniteDimensional 𝕜 (U ⧸ LinearMap.range B)],
    (¬ FiniteDimensional 𝕜 (LinearMap.ker (B.coprod C))) ↔
      ¬ FiniteDimensional 𝕜 W := by
  sorry

end OMA.S_mo_467036
