import OMAStatements.S_mo_402113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c₁ c₂ N₁ N₂ G₁ G₂ a₁ a₂ hf hc1 hc2 hc1' hc2' hN1 hN2 hG1 hG2
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf.fderiv_right (by rw [one_add_one_eq_two])
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ f p := hf.isSymmSndFDerivAt (by simp)
  have key : ∀ (c N : ℝ → E) (G : ℝ → ℝ) (v a : E), c 0 = p →
      HasDerivWithinAt c v (Set.Iic 0) 0 → HasDerivWithinAt N a (Set.Iic 0) 0 →
      (∀ t ∈ Set.Iic (0 : ℝ), G t = fderiv ℝ f (c t) (N t)) →
      derivWithin G (Set.Iic 0) 0
        = fderiv ℝ (fderiv ℝ f) p v (N 0) + fderiv ℝ f p a := by
    intro c N G v a hc hc' hN hG
    have hd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (c 0) := by
      rw [hc]; exact hd
    have h1 : HasDerivWithinAt (fun t => fderiv ℝ f (c t))
        (fderiv ℝ (fderiv ℝ f) p v) (Set.Iic 0) 0 :=
      hd'.comp_hasDerivWithinAt 0 hc'
    have h2 := h1.clm_apply hN
    have h3 : HasDerivWithinAt G
        (fderiv ℝ (fderiv ℝ f) p v (N 0) + fderiv ℝ f (c 0) a) (Set.Iic 0) 0 :=
      h2.congr_of_mem hG (by simp)
    rw [h3.derivWithin (uniqueDiffWithinAt_Iic 0), hc]
  rw [key c₁ N₁ G₁ (N₂ 0) a₁ hc1 hc1' hN1 hG1, key c₂ N₂ G₂ (N₁ 0) a₂ hc2 hc2' hN2 hG2,
    add_sub_cancel_right, add_sub_cancel_right]
  exact hsymm.eq _ _
