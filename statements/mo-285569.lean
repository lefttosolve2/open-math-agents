import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Logic.Nontrivial.Defs

/-!
# Local vs global homogeneity of topological spaces

Source: https://mathoverflow.net/questions/285569
Credit: @gawydion

The question asks whether there exists a (nontrivial) rigid topological space `X` (meaning its
homeomorphism group is trivial) that is locally homogeneous in the sense that any two points
`x, y : X` admit open neighborhoods `Ox` and `Oy` with a homeomorphism `h : Ox ≃ₜ Oy` sending
`x` to `y`.

Conventions:
* We include `Nontrivial X` to exclude the degenerate one-point space.
-/

namespace OMA.S_mo_285569

/-- A topological space is rigid if its only self-homeomorphism is the identity. -/
def IsRigid (X : Type) [TopologicalSpace X] : Prop :=
  ∀ h : X ≃ₜ X, h = Homeomorph.refl X

/-- A topological space is locally homogeneous if any two points have homeomorphic open
neighborhoods via a homeomorphism taking the first point to the second. -/
def IsLocallyHomogeneous (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X,
    ∃ (Ox Oy : Set X) (hx : x ∈ Ox) (hy : y ∈ Oy),
      IsOpen Ox ∧ IsOpen Oy ∧
      ∃ h : Ox ≃ₜ Oy, h ⟨x, hx⟩ = ⟨y, hy⟩

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ IsRigid X ∧ IsLocallyHomogeneous X := by
  sorry

end OMA.S_mo_285569
