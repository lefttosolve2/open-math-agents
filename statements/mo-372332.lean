import Mathlib

/-!
# Quotients of a separable isometrically universal Banach space
https://mathoverflow.net/questions/372332

M. González supplies separability and isometric universality as a sufficient
condition. Every closed-subspace quotient is linearly isometric to a closed
subspace of the original space, including the finite-dimensional-kernel case.
-/

open TopologicalSpace

namespace OMA.S_mo_372332

universe u v

theorem main :
    ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜]
      (B : Type v) [NormedAddCommGroup B] [NormedSpace 𝕜 B]
      [CompleteSpace B] [SeparableSpace B],
      (∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [CompleteSpace X] [SeparableSpace X], Nonempty (X →ₗᵢ[𝕜] B)) →
      ∀ (M : Submodule 𝕜 B), IsClosed (M : Set B) →
        ∃ N : Submodule 𝕜 B, IsClosed (N : Set B) ∧ Nonempty ((B ⧸ M) ≃ₗᵢ[𝕜] N) := by
  sorry

end OMA.S_mo_372332
