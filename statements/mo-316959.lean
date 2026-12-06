import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Topology of connected subsets of the $3$-torus

Source: https://mathoverflow.net/questions/316959
Question and answer by Klaas. Formalization credit: @momiji555.
Answer: https://mathoverflow.net/a/317078

We use the standard model Y = (R/Z)^3 with covering space R^3. The source
identifies H^1(Y;R) with R^3: the vector a represents the constant 1-form
sum a_i dx_i. Its restriction to an open U is exact precisely when every
closed loop in U has zero period. A lift of such a loop has displacement v
in Z^3, and that period is the Euclidean inner product of a and v. Thus the
orthogonal complement of the span of loop displacements is exactly the
restriction kernel A or B in the question, in these canonical coordinates.
All continuous loops can be used, since periods depend only on homotopy.

Smooth boundary is expressed on the covering space by local smooth defining
functions with nonzero differential, with the domain on their positive side.
This is a local condition and does not assume a global defining function.
Connectedness uses IsPreconnected, allowing empty sets under the usual
topological convention; these degenerate cases satisfy the conclusions too.
The boundary bound is an injection of its set of connected components into
Fin 2, so it also asserts finiteness rather than using a cardinal function
that could return zero on infinite types.

The source has an informal answer. This file registers the two statements
(the trichotomy and the boundary-component bound), not a new proof.
-/

namespace OMA.S_mo_316959

open scoped ContDiff

abbrev Cover := EuclideanSpace ℝ (Fin 3)

abbrev Torus := Fin 3 → AddCircle (1 : ℝ)

noncomputable def project (x : Cover) : Torus :=
  fun i => (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (x i)

def exterior (U : Set Torus) : Set Torus := (closure U)ᶜ

def LoopDisplacements (U : Set Torus) : Set Cover :=
  {v | ∃ γ : ℝ → Cover,
    ContinuousOn γ (Set.Icc 0 1) ∧
    project (γ 0) = project (γ 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, project (γ t) ∈ U) ∧
    v = γ 1 - γ 0}

noncomputable def restrictionKernel (U : Set Torus) : Submodule ℝ Cover :=
  (Submodule.span ℝ (LoopDisplacements U)).orthogonal

def SmoothlyBounded (U : Set Torus) : Prop :=
  ∀ x ∈ frontier (project ⁻¹' U),
    ∃ W : Set Cover, IsOpen W ∧ x ∈ W ∧
      ∃ f : Cover → ℝ,
        ContDiffOn ℝ ∞ f W ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
        ∀ y ∈ W, (y ∈ project ⁻¹' U ↔ 0 < f y)

theorem main :
    ∀ U : Set Torus,
      IsOpen U → IsPreconnected U → SmoothlyBounded U →
      IsOpen (exterior U) → IsPreconnected (exterior U) →
      SmoothlyBounded (exterior U) →
      (restrictionKernel U = ⊥ ∨ restrictionKernel (exterior U) = ⊥ ∨
        (restrictionKernel U = restrictionKernel (exterior U) ∧
          Module.finrank ℝ (restrictionKernel U) = 1)) ∧
      Nonempty (ConnectedComponents (↥(frontier U)) ↪ Fin 2) := by
  sorry

end OMA.S_mo_316959
