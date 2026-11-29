import OMAStatements.S_mo_456224
import Mathlib

/-! Proof. Write `G = A Aᵀ`. Since `rank (A Aᵀ) = rank A = m`, the linear map of `G` on `ℚ^m`
is surjective, hence injective, so `det G ≠ 0` and `G G⁻¹ = 1`. Then
`A (v + Aᵀ G⁻¹ (b - A v)) = A v + G G⁻¹ (b - A v) = b`. For any `y` with `A y = b`, put
`c = corrected A b v` and `d = y - c`; then `A d = 0`, and `c - v = Aᵀ w` is orthogonal to `d`
(`(Aᵀ w) ⬝ d = w ⬝ (A d) = 0`). Hence `|y - v|² = |c - v|² + |d|² ≥ |c - v|²`. -/

open OMA.S_mo_456224 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_456224.main := by
  intro m n A b v hrank
  have hdet : IsUnit (A * Aᵀ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsurj : Function.Surjective (A * Aᵀ).mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      have h1 : (A * Aᵀ).rank = m := by rw [rank_self_mul_transpose, hrank]
      rw [Matrix.rank] at h1
      rw [h1, Module.finrank_fin_fun]
    have hinj : Function.Injective (A * Aᵀ).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    apply hw
    apply hinj
    rw [Matrix.mulVecLin_apply, hGw, map_zero]
  have hAc : A *ᵥ corrected A b v = b := by
    unfold corrected
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    abel
  refine ⟨hAc, fun y hy => ?_⟩
  have hcv : corrected A b v - v = Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (b - A *ᵥ v)) := by
    unfold corrected
    abel
  have hAd : A *ᵥ (y - corrected A b v) = 0 := by
    rw [mulVec_sub, hy, hAc, sub_self]
  have horth : (corrected A b v - v) ⬝ᵥ (y - corrected A b v) = 0 := by
    rw [hcv, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hAd, zero_dotProduct]
  have hdd : 0 ≤ (y - corrected A b v) ⬝ᵥ (y - corrected A b v) := by
    have := dotProduct_self_star_nonneg (y - corrected A b v)
    rwa [star_trivial] at this
  have hsplit : y - v = (corrected A b v - v) + (y - corrected A b v) := by abel
  unfold sqdist
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth,
    dotProduct_comm (y - corrected A b v) (corrected A b v - v), horth]
  linarith
