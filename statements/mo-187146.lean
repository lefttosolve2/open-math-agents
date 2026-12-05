import Mathlib

/-!
# Combinatorial types of polytopes with few vertices and facets

The uniform bound discussed in [MathOverflow 187146](https://mathoverflow.net/questions/187146).
A positive-dimensional polytope is a finite convex hull with nonempty interior
in its Euclidean ambient space. Vertices are extreme points. The face poset
consists of the empty face and intersections with supporting level sets of
linear functionals, including the whole polytope. Facets are maximal nonempty
proper faces. Cardinality bounds use `encard` so they require genuine finiteness.
The combinatorial type is the face poset up to order isomorphism. The bound is
expressed by a finite family of representatives in each dimension, with one
size bound depending only on the two allowed excesses.
-/

namespace OMA.S_mo_187146

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsFace {d : ℕ} (P F : Set (Ambient d)) : Prop :=
  F = ∅ ∨ ∃ (ℓ : Ambient d →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ x ∈ P, ℓ x ≤ c) ∧ F = P ∩ {x | ℓ x = c}

abbrev FacePoset {d : ℕ} (P : Set (Ambient d)) := {F : Set (Ambient d) // IsFace P F}

def facets {d : ℕ} (P : Set (Ambient d)) : Set (Set (Ambient d)) :=
  {F | F.Nonempty ∧ IsFace P F ∧ F ≠ P ∧
    ∀ G, IsFace P G → F ⊂ G → G = P}

def Qualifies {d : ℕ} (a b : ℕ) (P : Set (Ambient d)) : Prop :=
  (∃ vertices : Finset (Ambient d), P = convexHull ℝ (vertices : Set (Ambient d))) ∧
    (interior P).Nonempty ∧
    (Set.extremePoints ℝ P).encard ≤ (↑(d + 1 + a) : ENat) ∧
    (facets P).encard ≤ (↑(d + 1 + b) : ENat)

theorem main :
    ∀ a b : ℕ, ∃ C : ℕ, ∀ d : ℕ, 0 < d →
      ∃ (m : ℕ) (representative : Fin m → Set (Ambient d)),
        m ≤ C ∧ (∀ i, Qualifies a b (representative i)) ∧
        ∀ P : Set (Ambient d), Qualifies a b P →
          ∃ i, Nonempty (FacePoset P ≃o FacePoset (representative i)) := by
  sorry

end OMA.S_mo_187146
