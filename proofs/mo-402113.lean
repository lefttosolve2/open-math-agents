import OMAStatements.S_mo_402113
import Mathlib

/-!
Both one-sided derivatives are computed by the chain rule and the product rule for evaluation of
continuous linear maps: each equals the second derivative of f at p on the two normals plus the
first derivative applied to a₁ (resp. a₂). The second derivative is symmetric since f is C^2.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c₁ c₂ N₁ N₂ G₁ G₂ a₁ a₂ hf h1 h2 hc1 hc2 hN1 hN2 hG1 hG2
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hH := hD.hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ f p := hf.isSymmSndFDerivAt (by simp)
  have hu : UniqueDiffWithinAt ℝ (Iic (0:ℝ)) 0 := uniqueDiffWithinAt_Iic 0
  have h0 : (0:ℝ) ∈ Iic (0:ℝ) := Set.mem_Iic.mpr le_rfl
  have k1 : HasDerivWithinAt G₁
      (fderiv ℝ (fderiv ℝ f) p (N₂ 0) (N₁ 0) + fderiv ℝ f p a₁) (Iic 0) 0 := by
    have hl : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (c₁ 0) := by
      rw [h1]; exact hH
    have hA := hl.comp_hasDerivWithinAt 0 hc1
    have hB := hA.clm_apply hN1
    rw [Function.comp_apply, h1] at hB
    exact hB.congr (fun t ht => hG1 t ht) (hG1 0 h0)
  have k2 : HasDerivWithinAt G₂
      (fderiv ℝ (fderiv ℝ f) p (N₁ 0) (N₂ 0) + fderiv ℝ f p a₂) (Iic 0) 0 := by
    have hl : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (c₂ 0) := by
      rw [h2]; exact hH
    have hA := hl.comp_hasDerivWithinAt 0 hc2
    have hB := hA.clm_apply hN2
    rw [Function.comp_apply, h2] at hB
    exact hB.congr (fun t ht => hG2 t ht) (hG2 0 h0)
  rw [k1.derivWithin hu, k2.derivWithin hu, hs.eq (N₂ 0) (N₁ 0), add_sub_cancel_right,
    add_sub_cancel_right]
