import Mathlib

/-!
# A question on the theorem of Minkowski-Hlawka

Source: https://mathoverflow.net/questions/130866
Credit: @SirMacke

The critical determinant `Δ(S)` of a set `S ⊆ ℝⁿ` is the infimum of the determinants
(covolumes) of all lattices that meet `S` only at the origin. The question asks whether the
linear-invariant functional `S ↦ vol(S) / Δ(S)` attains its greatest lower bound
(1) on the space of compact star-shaped bodies, and
(2) on the space of convex bodies that contain the origin as an interior point.

Conventions (standard readings, stated here because the source does not spell them out):
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure; we take `n ≥ 2`, the range of the
  Minkowski-Hlawka theorem the question builds on (it fails for `n = 1`).
* A lattice is a discrete `ℤ`-submodule spanning `ℝⁿ` (`IsZLattice`); its determinant is
  `ZLattice.covolume`.
* A (compact) star body is, as in Gruber's book, a compact set with the origin in its
  interior such that every ray from the origin meets its boundary in exactly one point; we
  express this as: for every `x ∈ S` and `0 ≤ t < 1`, `t • x` lies in the interior of `S`.
* A convex body is a nonempty compact convex set (`ConvexBody`).
* "Attains its greatest lower bound" means: some body `K` of the class satisfies
  `vol(K)/Δ(K) ≤ vol(S)/Δ(S)` for every body `S` of the class.
The question is a yes/no question; `main` states the affirmative answer to both parts, as
asked ("(1) ... and (2) ..."). The asker is mainly interested in part (2).
-/

namespace OMA.S_mo_130866

open MeasureTheory

/-- The critical determinant of `S ⊆ ℝⁿ`: the infimum of the covolumes of all lattices `L`
with `L ∩ S ⊆ {0}`. -/
noncomputable def criticalDeterminant {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {d : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ x ∈ L, x ∈ S → x = 0) ∧ ZLattice.covolume L = d}

/-- The functional `S ↦ vol(S) / Δ(S)`. -/
noncomputable def ratio {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  volume.real S / criticalDeterminant S

/-- A compact star body (with respect to the origin): compact, origin in the interior, and
every ray from the origin meets the boundary exactly once. -/
def IsStarBody {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact S ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ interior S ∧
    ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → t < 1 → t • x ∈ interior S

/-- For every `n ≥ 2`, the functional `S ↦ vol(S)/Δ(S)` attains its infimum (1) on compact
star bodies and (2) on convex bodies containing the origin as an interior point. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∃ K : Set (EuclideanSpace ℝ (Fin n)), IsStarBody K ∧
          ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsStarBody S → ratio K ≤ ratio S) ∧
      (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
          ∀ S : ConvexBody (EuclideanSpace ℝ (Fin n)),
            (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (S : Set (EuclideanSpace ℝ (Fin n))) →
              ratio (K : Set (EuclideanSpace ℝ (Fin n))) ≤ ratio (S : Set (EuclideanSpace ℝ (Fin n)))) := by
  sorry

end OMA.S_mo_130866
