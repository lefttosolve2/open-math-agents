import Mathlib

/-!
# Union of Two Faces, using the Jordan Curve Theorem

Source: https://mathoverflow.net/questions/295013
Credit: @SirMacke

Four distinct points `v₁ v₂ v₃ v₄` in the plane, and arcs `A₁₂, A₂₃, A₃₄, A₄₁` forming the
cycle `C = v₁v₂v₃v₄v₁` (a simple closed curve: consecutive arcs share only their common
endpoint, opposite arcs are disjoint). An arc `A₁₃` from `v₁` to `v₃` lies in `Int(C)`
apart from its endpoints. The claim (the displayed equation of the source) is
`Int(C) = Int(C₁₂₃₁) ∪ Int(A₁₃) ∪ Int(C₁₃₄₁)`,
where `C₁₂₃₁ = A₁₂ ∪ A₂₃ ∪ A₁₃`, `C₁₃₄₁ = A₁₃ ∪ A₃₄ ∪ A₄₁`, and `Int(A₁₃)` is the arc without
its endpoints.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`.
* An arc between `a` and `b` is the image of `[0,1]` under a continuous injective map sending
  `0 ↦ a` and `1 ↦ b` (a Jordan arc).
* `Int(K)` for a closed curve `K` is the union of the bounded connected components of the
  complement of `K` (by the Jordan curve theorem, the interior region of `K`). This avoids
  presupposing the Jordan curve theorem in the definition.
-/

namespace OMA.S_mo_295013

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `A` is a Jordan arc with endpoints `a` and `b`. -/
def IsArc (A : Set Plane) (a b : Plane) : Prop :=
  ∃ γ : ℝ → Plane, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ A = γ '' Set.Icc 0 1

/-- The interior region of a curve `K`: the points off `K` whose connected component in the
complement of `K` is bounded. -/
def interiorRegion (K : Set Plane) : Set Plane :=
  {z | z ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

theorem main :
    ∀ (v₁ v₂ v₃ v₄ : Plane), v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
    ∀ (A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ : Set Plane),
      IsArc A₁₂ v₁ v₂ → IsArc A₂₃ v₂ v₃ → IsArc A₃₄ v₃ v₄ → IsArc A₄₁ v₄ v₁ →
      IsArc A₁₃ v₁ v₃ →
      -- `C` is a cycle: the four arcs meet only at their shared endpoints
      A₁₂ ∩ A₂₃ = {v₂} → A₂₃ ∩ A₃₄ = {v₃} → A₃₄ ∩ A₄₁ = {v₄} → A₄₁ ∩ A₁₂ = {v₁} →
      A₁₂ ∩ A₃₄ = ∅ → A₂₃ ∩ A₄₁ = ∅ →
      -- `A₁₃` lies in `Int(C)` apart from its endpoints
      A₁₃ \ {v₁, v₃} ⊆ interiorRegion (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) →
      interiorRegion (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) =
        interiorRegion (A₁₂ ∪ A₂₃ ∪ A₁₃) ∪ (A₁₃ \ {v₁, v₃}) ∪
          interiorRegion (A₁₃ ∪ A₃₄ ∪ A₄₁) := by
  sorry

end OMA.S_mo_295013
