import OMAStatements.S_mo_230618

namespace OMA.P_mo_230618

open OMA.S_mo_230618
open scoped InnerProductSpace

theorem solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · -- ContDiff ℝ ⊤ (extension e)
    unfold extension
    have h1 : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
    have h2 : ContDiff ℝ ⊤ (fun x : E => ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e) :=
      (contDiff_const.mul (contDiff_const.add h1)).smul contDiff_const
    have h3 : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ • x) :=
      (contDiff_const.inner ℝ contDiff_id).smul contDiff_id
    exact h2.sub h3
  · -- ⟪x, x⟫ = 1 → extension e x = e - ⟪e, x⟫ • x
    intro x hx
    unfold extension
    rw [hx]
    norm_num
  · -- Symmetric part of fderiv ℝ (extension e) x!
    intro x u v
    have h_inner_xx : HasFDerivAt (fun y : E => ⟪y, y⟫_ℝ)
        (2 • (innerSL ℝ x)) x := by
      have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      refine h1.congr_fderiv ?_
      ext w
      simp [real_inner_comm x w, two_smul]
    have h_part1 : HasFDerivAt (fun y : E => ((1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ)) • e)
        ((innerSL ℝ x).smulRight e) x := by
      have h1 : HasFDerivAt (fun y : E => (1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ))
          ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
        (h_inner_xx.const_add 1).const_mul (1 / 2 : ℝ)
      have h2 := h1.smul_const e
      refine h2.congr_fderiv ?_
      ext w
      simp
    have h_inner_ex : HasFDerivAt (fun y : E => ⟪e, y⟫_ℝ) (innerSL ℝ e) x :=
      (innerSL ℝ e).hasFDerivAt
    have h_part2 : HasFDerivAt (fun y : E => ⟪e, y⟫_ℝ • y)
        ((innerSL ℝ e).smulRight x + ⟪e, x⟫_ℝ • ContinuousLinearMap.id ℝ E) x := by
      have h1 := h_inner_ex.smul (hasFDerivAt_id x)
      refine h1.congr_fderiv ?_
      ext w
      simp [add_comm]
    have h_ext : HasFDerivAt (extension e)
        ((innerSL ℝ x).smulRight e -
          ((innerSL ℝ e).smulRight x + ⟪e, x⟫_ℝ • ContinuousLinearMap.id ℝ E)) x :=
      h_part1.sub h_part2
    rw [h_ext.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm u e, real_inner_comm u x, real_inner_comm v x, real_inner_comm v e]
    ring

end OMA.P_mo_230618

theorem OMA.solution : type_of% @OMA.S_mo_230618.main :=
  OMA.P_mo_230618.solution
