import Mathlib

/-!
# Comparing the two projections in the four-way split

https://mathoverflow.net/questions/242720

For a realized split into four equal blocks, experiment A projects onto the
span of the first block. Experiment B projects onto the retained positive
principal eigendirections of that block. The empirical correlation operator
here is the scatter operator in the coordinates used for both projections,
up to a scalar normalization. The center may be zero or the block mean.
Experiment A preserves the first block exactly and loses no more distance
than B on any pair from the four blocks.
-/

namespace OMA.S_mo_242720

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def trainingSpan {n d : ℕ} (data : Fin 4 → Fin n → Point d) :
    Submodule ℝ (Point d) :=
  Submodule.span ℝ (Set.range (data 0))

noncomputable def scatter {n d : ℕ} (block : Fin n → Point d) (center x : Point d) :
    Point d :=
  ∑ i, inner ℝ (block i - center) x • (block i - center)

theorem main : ∀ {n d k : ℕ}, 4 * n < d → (0 < k ∧ k < n) →
    ∀
    (data : Fin 4 → Fin n → Point d) (center : Point d)
    (hc : center ∈ trainingSpan data) (e : Fin k → Point d) (eigenvalue : Fin k → ℝ)
    (hpos : ∀ j, 0 < eigenvalue j)
    (he : ∀ j, scatter (data 0) center (e j) = eigenvalue j • e j),
    let projA := (trainingSpan data).starProjection
    let projB := (Submodule.span ℝ (Set.range e)).starProjection
    (∀ i j, dist (projA (data 0 i)) (projA (data 0 j)) = dist (data 0 i) (data 0 j)) ∧
    (∀ a b i j, dist (projB (data a i)) (projB (data b j)) ≤
      dist (projA (data a i)) (projA (data b j)) ∧
      dist (projA (data a i)) (projA (data b j)) ≤ dist (data a i) (data b j)) := by
  sorry

end OMA.S_mo_242720
