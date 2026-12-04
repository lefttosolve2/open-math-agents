import Mathlib

/-!
# Voronoi cells of 3A₆ ⊂ SU(3)

Source: https://mathoverflow.net/questions/501779
Credit: @bufoproover

The elements of an embedded 3A₆ give a Voronoi tessellation of SU(3) with
respect to a bi-invariant metric, with 1080 mutually congruent cells. Is each
cell simply connected? The statement below asserts the affirmative.

The matrix indices are `Fin 3`, and A₆ is the alternating group on `Fin 6`.
An embedded 3A₆ is a subgroup of U(3) lying in SU(3) that is a perfect central
extension of A₆ with kernel of order three.

The metric is the intrinsic bi-invariant Riemannian distance. For every
positive scale, the distance from x to y is the infimum of the scaled
Frobenius norms of the traceless skew-Hermitian logarithms of x⁻¹y. These
scales account for all bi-invariant Riemannian distances on SU(3).

There is one closed cell per subgroup element p. It contains every point
whose distance to p is no greater than its distance to any subgroup element,
so ties are included. Simple connectedness means path connectedness and
null-homotopy of every loop in the cell, with its subspace topology.
-/

namespace OMA.S_mo_501779

open scoped Matrix.Norms.Frobenius

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev U3 := ↥(Matrix.unitaryGroup (Fin 3) ℂ)
abbrev SU3 := ↥(Matrix.specialUnitaryGroup (Fin 3) ℂ)

def IsEmbeddedValentiner (H : Subgroup U3) : Prop :=
  (∀ g : ↥H, g.val.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
    Group.IsPerfect ↥H ∧
      ∃ π : ↥H →* ↥(alternatingGroup (Fin 6)),
        Function.Surjective π ∧ π.ker ≤ Subgroup.center ↥H ∧ Nat.card ↥(π.ker) = 3

noncomputable def su3Dist (c : ℝ) (x y : SU3) : ℝ :=
  sInf {r : ℝ | ∃ A : Mat3,
    A ∈ skewAdjoint Mat3 ∧ Matrix.trace A = 0 ∧
      NormedSpace.exp A = Matrix.conjTranspose x.val * y.val ∧ r = c * ‖A‖}

noncomputable def voronoiCell (c : ℝ) (H : Subgroup U3)
    (hH : IsEmbeddedValentiner H) (p : ↥H) : Set SU3 :=
  {x | ∀ q : ↥H,
    su3Dist c x ⟨p.val.val, hH.1 p⟩ ≤ su3Dist c x ⟨q.val.val, hH.1 q⟩}

theorem main :
    ∀ (c : ℝ), 0 < c →
      ∀ (H : Subgroup U3) (hH : IsEmbeddedValentiner H) (p : ↥H),
        IsSimplyConnected (voronoiCell c H hH p) := by
  sorry

end OMA.S_mo_501779
