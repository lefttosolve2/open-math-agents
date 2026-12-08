import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# MathOverflow 316866: Corner product of `e : E^0 ↪ E^1` with `b^n : ∂Δ^n ↪ Δ^n`

For `E^k = cosk_0(Δ^k)`, let `e : E^0 ↪ E^1` be the vertex inclusion induced by
`δ_1 : Δ^0 ↪ Δ^1` (selecting the vertex `0`), and let `b^n : ∂Δ^n ↪ Δ^n` be the boundary
inclusion. Harry Gindi asks whether, for every `n > 0`, the corner product (pushout-product)
`e □ b^n : E^0 × Δ^n ⊔_{E^0 × ∂Δ^n} E^1 × ∂Δ^n ↪ E^1 × Δ^n` is a relative cell complex for
the inner horn inclusions `{Λ^k_i ↪ Δ^k | 0 < i < k}`, i.e. lies in the closure of
`SSet.innerHornInclusions` under coproducts, pushouts, and transfinite compositions (without
taking retracts).
-/

namespace OMA.S_mo_316866

open CategoryTheory CategoryTheory.MonoidalCategory Simplicial SSet

universe u

/-- The vertex inclusion `e : E^0 = cosk_0(Δ^0) ↪ E^1 = cosk_0(Δ^1)` induced by
`δ_1 : Δ^0 ↪ Δ^1` (selecting vertex `0`). -/
noncomputable def vertexInclusion :
    (SSet.cosk.{u} 0).obj Δ[0] ⟶ (SSet.cosk.{u} 0).obj Δ[1] :=
  (SSet.cosk.{u} 0).map (SSet.stdSimplex.δ (1 : Fin 2))

/-- For every `n > 0`, the corner product `e □ b^n` is a relative cell complex for the inner
horn inclusions. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
      MorphismProperty.transfiniteCompositions.{u}
        (MorphismProperty.coproducts.{u} SSet.innerHornInclusions.{u}).pushouts
        (Arrow.mk vertexInclusion.{u} □ Arrow.mk (SSet.boundary.{u} n).ι).hom := by
  sorry

end OMA.S_mo_316866
