import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Constructions

/-!
# Do D-spaces have universal objects (a reflection in Top)?

Source: https://mathoverflow.net/questions/216314

A topological space `(X, τ)` is called a *`D`-space* if for every neighborhood assignment
`N : X → Set X` (with `N x ∈ nhds x` for each `x ∈ X`), there exists a closed discrete subset
`D ⊆ X` such that `{N x : x ∈ D}` covers `X`.

The source asks whether every topological space `X` admits a universal continuous map into a
`D`-space: a `D`-space `X_D` and a continuous map `ε_D : X → X_D` such that every continuous map
`f : X → Z` to any `D`-space `Z` factors uniquely through `ε_D` via a continuous map
`f_D : X_D → Z` (`f = f_D ∘ ε_D`).

The answer is negative: the 2-point indiscrete space `X` admits no such reflection. Any continuous
inclusion into the 3-point `D`-space `Z = {0, 1, 2}` with open sets `{∅, {0, 1}, {0, 1, 2}}`
forces `ε_D` to be injective, so `X_D` cannot consist of just the two image points (which would
inherit the 2-point indiscrete topology and fail to be a `D`-space); any third point in `X_D` then
yields two distinct continuous extensions `X_D → Z` of `f`, contradicting uniqueness.

Conventions:
* `N x ∈ nhds x` captures a neighborhood of `x` in Mathlib's neighborhood-filter formulation.
* A closed discrete subset `D ⊆ X` is formalised as `IsClosed D ∧ DiscreteTopology D` (with the
  subspace topology on `D`).
-/

namespace OMA.S_mo_216314

/-- A topological space `X` is a `D`-space if every neighborhood assignment `N : X → Set X` admits
a closed discrete subset `D ⊆ X` whose assigned neighborhoods cover `X`. -/
def IsDSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x : X, N x ∈ nhds x) →
    ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ (⋃ x ∈ D, N x) = Set.univ

/-- Does every topological space admit a universal continuous map into a `D`-space? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      ∃ (XD : Type) (_ : TopologicalSpace XD) (ε : X → XD),
        IsDSpace XD ∧ Continuous ε ∧
          ∀ (Z : Type) [TopologicalSpace Z], IsDSpace Z →
            ∀ f : X → Z, Continuous f →
              ∃! fD : XD → Z, Continuous fD ∧ f = fD ∘ ε := by
  sorry

end OMA.S_mo_216314
