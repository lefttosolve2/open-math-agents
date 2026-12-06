import OMAStatements.S_mo_230618
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  have hext : OMA.S_mo_230618.extension e =
      fun x : E => ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x := by
    funext x; rfl
  have hD : ∀ x u : E, fderiv ℝ (OMA.S_mo_230618.extension e) x u =
      ⟪x, u⟫_ℝ • e - (⟪e, u⟫_ℝ • x + ⟪e, x⟫_ℝ • u) := by
    intro x u
    have h1 : HasFDerivAt (fun y : E => ⟪y, y⟫_ℝ) _ x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have h2 := ((h1.const_add 1).const_mul (1 / 2 : ℝ)).smul_const e
    have h3 : HasFDerivAt (fun y : E => ⟪e, y⟫_ℝ) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
    have h4 := h3.smul (hasFDerivAt_id x)
    have h5 := h2.sub h4
    have h6 : HasFDerivAt (fun y : E => ((1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ)) • e - ⟪e, y⟫_ℝ • y) _ x := h5
    rw [hext, h6.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.add_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
    rw [real_inner_comm u x]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [hext]
    have hc1 : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
    have hc2 : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
    exact ((contDiff_const.mul (contDiff_const.add hc1)).smul contDiff_const).sub
      (hc2.smul contDiff_id)
  · intro x hx
    rw [hext]; simp only [hx]; norm_num
  · intro x u v
    rw [hD, hD]
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm e u, real_inner_comm x u]
    ring
