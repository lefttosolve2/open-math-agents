import Mathlib

/-!
# Finite codimensional subspaces of L(X,Y)

Source: https://mathoverflow.net/questions/126682
Credit: @SirMacke

Let `X` and `Y` be separable Banach spaces and `L(X,Y)` the Banach space of bounded linear
operators from `X` to `Y`. Suppose `A` is a norm closed finite codimensional subspace of
`L(X,Y)`. The question asks: for which spaces `X` and `Y` is `A` Borel in the strong operator
topology (the topology of pointwise convergence of operators)? (After the edit in the source,
the property asked about is being Borel, not being closed.)

Formalization notes:
* The question asks for a classification of the pairs `(X, Y)` and does not propose one, so a
  classification cannot be stated. `main` states the affirmative universal reading of the
  question: for EVERY pair of separable Banach spaces, every norm closed finite codimensional
  subspace of `L(X,Y)` is Borel for the strong operator topology. This follows the repository's
  convention for open-ended MathOverflow questions (compare `statements/mo-106066.lean`).
  A disproof of `main` exhibits one pair `(X, Y)` and one such subspace that is not Borel.
* The scalar field is not fixed by the source; it is any `RCLike` field (real or complex).
* Banach space: `NormedAddCommGroup` + `NormedSpace 𝕜` + `CompleteSpace`; separable:
  `TopologicalSpace.SeparableSpace`. The spaces live in `Type`, which is no restriction up to
  isomorphism for separable spaces.
* `L(X,Y)` is `X →L[𝕜] Y` with its operator norm. "Norm closed" is `IsClosed` for the norm
  topology; "finite codimensional" is finite dimensionality of the quotient `L(X,Y) ⧸ A`.
* The strong operator topology `sot` is the topology induced by the coercion of operators to
  functions `X → Y` with the product (pointwise convergence) topology. "Borel" means
  membership in the Borel σ-algebra of that topology.
* Remark from the source's comments (not stated here): when `Y` is the scalar field the
  strong operator topology on `X*` is the weak* topology, and the comments indicate that the
  answer is positive when `X` contains no copy of `ℓ₁` and negative when it does.
-/

namespace OMA.S_mo_126682

/-- The strong operator topology on `L(X,Y)`: pointwise convergence of operators. -/
def sot (𝕜 X Y : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : TopologicalSpace (X →L[𝕜] Y) :=
  TopologicalSpace.induced (fun T : X →L[𝕜] Y => (T : X → Y)) inferInstance

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X Y : Type)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      [TopologicalSpace.SeparableSpace Y]
      (A : Submodule 𝕜 (X →L[𝕜] Y)),
      IsClosed (A : Set (X →L[𝕜] Y)) →
      FiniteDimensional 𝕜 ((X →L[𝕜] Y) ⧸ A) →
      @MeasurableSet (X →L[𝕜] Y) (@borel _ (sot 𝕜 X Y)) (A : Set (X →L[𝕜] Y)) := by
  sorry

end OMA.S_mo_126682
