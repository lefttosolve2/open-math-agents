import Mathlib

/-!
# Finite-dimensional subspace and a finite-codimensional almost-complement

Source: https://mathoverflow.net/questions/360654
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: "Let U be a finite-dimensional subspace of an infinite-dimensional Banach space X.
Let ε > 0. Is there a finite-codimensional subspace V of X such that U ∩ V = {0} and
‖u‖ ≤ (1+ε)‖u+v‖ for every u ∈ U, v ∈ V ?"

`main` formalises exactly this, for Banach spaces over any scalar field 𝕜 that is ℝ or ℂ
(`RCLike 𝕜`). Finite codimension of `V` means that the quotient `X ⧸ V` is finite-dimensional;
`V` is an arbitrary linear subspace (no closedness demanded, as in the question). The answer
(Hahn-Banach applied to a finite net of the unit sphere of `U`) proves that the answer is yes.
-/

namespace OMA.S_mo_360654

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
    ∀ (U : Submodule 𝕜 X), FiniteDimensional 𝕜 U → ∀ ε : ℝ, 0 < ε →
    ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧ U ⊓ V = ⊥ ∧
      ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by sorry

end OMA.S_mo_360654
