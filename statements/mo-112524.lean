import Mathlib

/-!
# Smooth curves on smooth varieties

Claim: let `X` be a smooth, proper algebraic variety over a field `k`, of positive
dimension. Then `X` contains a smooth Zariski-closed curve.

Source: https://mathoverflow.net/questions/112524

-- Credit: @max-otc
-/

namespace OMA.S_mo_112524

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → Smooth f → IsProper f → 0 < topologicalKrullDim X →
      ∃ (C : Scheme.{u}) (i : C ⟶ X),
        IsClosedImmersion i ∧ IsIntegral C ∧ SmoothOfRelativeDimension 1 (i ≫ f) := by
  sorry

end OMA.S_mo_112524
