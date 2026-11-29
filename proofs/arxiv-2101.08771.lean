import OMAStatements.S_arxiv_2101_08771
import Mathlib

-- Proposition 2.6 of arXiv:2101.08771. With edge matrices V, W of the two simplices, the matrix
-- A = W * V⁻¹ is integral with unit determinant and sends each edge vector of S to the matching
-- edge vector of T, so x ↦ A x + (t 0 - A (s 0)) sends vertices to vertices, hence hull to hull.

open Matrix OMA.S_arxiv_2101_08771

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08771.main := by
  intro n s t hs ht
  unfold IsUnimodularSimplex at hs ht
  set V := edgeMatrix s with hV
  set W := edgeMatrix t with hW
  have hAV : W * V⁻¹ * V = W := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hs, Matrix.mul_one]
  have hvert : ∀ i, (W * V⁻¹) *ᵥ s i + (t 0 - (W * V⁻¹) *ᵥ s 0) = t i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · abel
    · have h1 : (W * V⁻¹) *ᵥ (s j.succ - s 0) = t j.succ - t 0 := by
        have h2 : (s j.succ - s 0) = V *ᵥ Pi.single j 1 := by
          ext r; simp [hV, edgeMatrix]
        have h3 : (t j.succ - t 0) = W *ᵥ Pi.single j 1 := by
          ext r; simp [hW, edgeMatrix]
        rw [h2, h3, Matrix.mulVec_mulVec, hAV]
      rw [Matrix.mulVec_sub] at h1
      have h4 : (W * V⁻¹) *ᵥ s j.succ + (t 0 - (W * V⁻¹) *ᵥ s 0)
          = ((W * V⁻¹) *ᵥ s j.succ - (W * V⁻¹) *ᵥ s 0) + t 0 := by abel
      rw [h4, h1]; abel
  refine ⟨W * V⁻¹, t 0 - (W * V⁻¹) *ᵥ s 0, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact ht.mul ((Matrix.isUnit_nonsing_inv_det_iff).mpr hs)
  · set A := W * V⁻¹ with hA
    set b := t 0 - A *ᵥ s 0 with hb
    let g : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
      (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))).toAffineMap
        + AffineMap.const ℝ _ (fun r => (b r : ℝ))
    have hg : (fun x : Fin n → ℝ => (A.map (Int.cast : ℤ → ℝ)) *ᵥ x + fun r => (b r : ℝ)) = g := by
      funext x; simp [g]
    rw [hg]
    unfold polytope
    rw [AffineMap.image_convexHull, ← Set.range_comp]
    congr 2
    funext i
    have := hvert i
    funext r
    have h5 := congrFun this r
    simp only [g, Function.comp]
    simp only [AffineMap.coe_add, LinearMap.coe_toAffineMap, Pi.add_apply, Matrix.toLin'_apply,
      AffineMap.const_apply]
    rw [← h5]
    simp [Matrix.mulVec, dotProduct]
