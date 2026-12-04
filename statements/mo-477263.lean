import Mathlib

/-!
# A smooth equivariant quotient without an invariant complement

Source: https://mathoverflow.net/questions/477263

Scope: the explicitly stated necessity question for an invariant complement.
On the real plane the additive Lie group of real numbers acts by shearing.
The main bundle is the tangent bundle, written in its global coordinates.
The invariant subbundle is the horizontal tangent line and the quotient
is the vertical coordinate line. The smoothness and the identification
with the actual tangent action are part of the statement. The submodule
family in the final clause would give the fibers of any invariant
complement, even if no regularity were demanded of the family.
-/

open scoped Manifold

namespace OMA.S_mo_477263

abbrev Plane := ℝ × ℝ
abbrev TangentCoords := Plane × Plane
abbrev LineBundleCoords := Plane × ℝ

def shear (t : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

def tangentAction (input : ℝ × TangentCoords) : TangentCoords :=
  (shear input.1 input.2.1, shear input.1 input.2.2)

def lineAction (input : ℝ × LineBundleCoords) : LineBundleCoords :=
  (shear input.1 input.2.1, input.2.2)

def includeHorizontal (p : LineBundleCoords) : TangentCoords := (p.1, (p.2, 0))

def quotientProjection (p : TangentCoords) : LineBundleCoords := (p.1, p.2.2)

def horizontal : Submodule ℝ Plane := (LinearMap.snd ℝ ℝ ℝ).ker

theorem main :
    ContDiff ℝ ⊤ (fun p : ℝ × Plane => shear p.1 p.2) ∧
    ContDiff ℝ ⊤ tangentAction ∧ ContDiff ℝ ⊤ lineAction ∧
    ContDiff ℝ ⊤ includeHorizontal ∧ ContDiff ℝ ⊤ quotientProjection ∧
    (∀ x, shear 0 x = x) ∧ (∀ s t x, shear (s + t) x = shear s (shear t x)) ∧
    Function.Injective (fun t => shear t (0, 1)) ∧
    (∀ t (p : TangentBundle 𝓘(ℝ, Plane) Plane),
      tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane)
        (tangentMap 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (shear t) p) =
      tangentAction (t, tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane) p)) ∧
    Function.Injective includeHorizontal ∧ Function.Surjective quotientProjection ∧
    (∀ x v, v ∈ horizontal ↔ ∃ u : ℝ, includeHorizontal (x, u) = (x, v)) ∧
    (∀ x v, quotientProjection (x, v) = (x, 0) ↔ v ∈ horizontal) ∧
    (∀ t p, includeHorizontal (lineAction (t, p)) = tangentAction (t, includeHorizontal p)) ∧
    (∀ t p, quotientProjection (tangentAction (t, p)) = lineAction (t, quotientProjection p)) ∧
    ¬ ∃ C : Plane → Submodule ℝ Plane,
      (∀ x, IsCompl horizontal (C x)) ∧
      (∀ t x v, v ∈ C x → shear t v ∈ C (shear t x)) := by
  sorry

end OMA.S_mo_477263
