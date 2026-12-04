import Mathlib

/-!
Source: https://mathoverflow.net/questions/226616/find-the-axis-of-symmetry-in-a-point-cloud

The update asks whether every finite cloud of unit quaternions can be rotated and
projected to reveal concentric regular rings of two to four points. This statement
gives a counterexample for orthogonal projection. Coincident projected positions
are merged, and a projected pole at the common center is allowed.
-/

namespace OMA.S_mo_226616

noncomputable section

open scoped BigOperators

/-- The optional projected pole is a singleton at the common center. Other blocks
are the vertices of actual noncollapsed regular polygons of two to four points. -/
def RegularRing (center : ℂ) (s : Finset ℂ) : Prop :=
  s = {center} ∨ ∃ (n : ℕ), 2 ≤ n ∧ n ≤ 4 ∧ ∃ u : ℂ, u ≠ 0 ∧
    s = (Finset.univ : Finset (Fin n)).image
      (fun i => center + u * Complex.exp (2 * Real.pi * Complex.I / n) ^ i.val)

def ringPartition (image : Finset ℂ) (center : ℂ) : Prop :=
  ∃ rings : Finset (Finset ℂ),
    (∀ r ∈ rings, ∀ s ∈ rings, r ≠ s → Disjoint r s) ∧
    rings.biUnion id = image ∧ ∀ r ∈ rings, RegularRing center r

abbrev Ambient := EuclideanSpace ℝ (Fin 4)

def planeComplexIsometry (W : Submodule ℝ Ambient) (hW : Module.finrank ℝ W = 2) : W ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.trans
    ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm

def orthogonalView (W : Submodule ℝ Ambient) (hW : Module.finrank ℝ W = 2)
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) : Quaternion ℝ →ₗ[ℝ] ℂ :=
  (planeComplexIsometry W hW).toLinearEquiv.toLinearMap.comp
    (W.orthogonalProjectionOnto.toLinearMap.comp
      (R.toLinearEquiv.toLinearMap.comp Quaternion.linearIsometryEquivTuple.toLinearEquiv.toLinearMap))

theorem main :
    ∃ q : Fin 15 → Quaternion ℝ, Function.Injective q ∧
      (∀ i, Quaternion.normSq (q i) = 1) ∧
      ∀ (W : Submodule ℝ Ambient) (hW : Module.finrank ℝ W = 2)
        (R : Ambient ≃ₗᵢ[ℝ] Ambient) (center : ℂ),
        ¬ ringPartition (Finset.univ.image (orthogonalView W hW R ∘ q)) center := by
  sorry

end

end OMA.S_mo_226616
