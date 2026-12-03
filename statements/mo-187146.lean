import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Polytopes with few vertices and few facets

Source: https://mathoverflow.net/questions/187146

A realization lists the vertices of a full-dimensional real convex polytope in
homogeneous coordinates. The first coordinate is one, and each listed point is
exposed by a linear functional that is positive at every other listed point.
The convex hull of the list is the polytope.

A nonnegative linear functional cuts out a face where it vanishes. Its positive
support is the complement of the vertex set of that face. The inclusion-minimal
nonempty such supports are exactly the complements of facets, including the
empty facet in dimension zero. Facet incidences determine the face lattice.

For each pair of bounds on the vertex and facet excesses, one natural number
bounds the number of incidence patterns needed in every dimension. A table of
that size covers all eligible realizations up to relabeling vertices. Each
entry covers at most one combinatorial type, and unused entries may be padded.
The question about an elementary proof is addressed by proving this uniform
bound directly.
-/

namespace OMA.S_mo_187146

/-- The listed points are precisely the vertices of their convex hull. -/
structure Realization (d n : ℕ) where
  point : Fin n → Fin (d + 1) → ℝ
  normalized : ∀ i, point i 0 = 1
  spanning : Submodule.span ℝ (Set.range point) = ⊤
  exposed : ∀ i, ∃ f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
    f (point i) = 0 ∧ ∀ j, j ≠ i → 0 < f (point j)

/-- The linear map evaluating a functional at all vertices. -/
def Realization.evaluation {d n : ℕ} (P : Realization d n) :
    ((Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := f (P.point i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vertex indices where a function is strictly positive. -/
noncomputable def positiveSupport {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

/-- A support of a nonnegative evaluation vector. -/
def IsSupport {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) (s : Finset (Fin n)) : Prop :=
  ∃ x ∈ U, (∀ i, 0 ≤ x i) ∧ positiveSupport x = s

/-- The nonincidences of a facet, as a set of vertices. -/
def FacetSupports {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) : Set (Finset (Fin n)) :=
  {s | s.Nonempty ∧ IsSupport U s ∧
    ∀ t : Finset (Fin n), t.Nonempty → IsSupport U t → t ⊆ s → s ⊆ t}

theorem main :
    ∀ α β : ℕ, ∃ C : ℕ, ∀ d : ℕ,
      ∃ table : Fin C → Σ n : ℕ, Set (Finset (Fin n)),
        ∀ (n : ℕ) (P : Realization d n),
          n ≤ d + 1 + α →
          (FacetSupports P.evaluation.range).ncard ≤ d + 1 + β →
          ∃ (j : Fin C) (e : Fin n ≃ Fin (table j).1),
            ∀ s : Finset (Fin n),
              s ∈ FacetSupports P.evaluation.range ↔ s.map e.toEmbedding ∈ (table j).2 := by
  sorry

end OMA.S_mo_187146
