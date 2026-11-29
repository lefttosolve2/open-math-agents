import Mathlib

/-!
# Line segments in a real-analytic boundary stratum

Source: https://mathoverflow.net/questions/90966.

Each piece of the boundary is a connected embedded real-analytic submanifold.
Its dimension is specified by local analytic changes of ambient coordinates
that send the piece to an open part of a coordinate subspace.

We state the negative answer. For `-1 < z < 1`, take the horizontal cross-section
of the domain to be the open disk with center `(1 - z², 0)` and radius `1 - z²`.
The circle boundaries over this open interval form one connected analytic surface,
and the two tip points complete the boundary. The surface contains the vertical
segment between `(0, 0, -1/2)` and `(0, 0, 1/2)`.
-/

open scoped ContDiff

namespace OMA.S_mo_90966

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The first `d` coordinates are free on this standard subspace. -/
def coordinateSubspace (n d : ℕ) : Set (Space n) :=
  {x | ∀ i : Fin n, d ≤ i.val → x i = 0}

/-- A connected analytic submanifold of the indicated dimension, with its
subspace topology and analytic ambient charts at all its points. -/
def IsAnalyticPiece {n : ℕ} (S : Set (Space n)) (d : ℕ) : Prop :=
  d ≤ n ∧ IsConnected S ∧
    ∀ x ∈ S, ∃ e : OpenPartialHomeomorph (Space n) (Space n),
      x ∈ e.source ∧ ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target ∧
      e '' (S ∩ e.source) = e.target ∩ coordinateSubspace n d

theorem main : ¬ (∀ (n k : ℕ) (D : Set (Space n)) (S : Fin k → Set (Space n))
    (dimension : Fin k → ℕ) (i₀ : Fin k),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    frontier D = ⋃ i, S i →
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    (∀ i, IsAnalyticPiece (S i) (dimension i)) →
    dimension i₀ = n - 1 → (∀ i, dimension i = n - 1 → i = i₀) →
    ∀ x y : Space n, x ≠ y → ¬ (segment ℝ x y ⊆ S i₀)) := by
  sorry

end OMA.S_mo_90966
