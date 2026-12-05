import OMAStatements.S_mo_230618

-- Proof against a statement another account has sent (pull request 139316); not merged yet.
-- DY(x) u = <x,u> e - <e,u> x - <e,x> u, whose symmetric part is -<e,x> times the identity.

open scoped InnerProductSpace
open OMA.S_mo_230618

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  have hfun : extension e = fun y : E =>
      ((1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ)) • e - ⟪e, y⟫_ℝ • y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    apply ContDiff.sub
    · exact (contDiff_const.mul (contDiff_const.add (contDiff_id.inner ℝ contDiff_id))).smul
        contDiff_const
    · exact (contDiff_const.inner ℝ contDiff_id).smul contDiff_id
  · intro x hx
    simp only [extension, hx]
    norm_num
  · intro x u v
    have H := (((((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_add 1).const_mul
      (1 / 2 : ℝ)).smul_const e).sub
      (((hasFDerivAt_const e x).inner ℝ (hasFDerivAt_id x)).smul (hasFDerivAt_id x))
    have H2 : HasFDerivAt (extension e) _ x := H
    rw [H2.fderiv]
    simp [fderivInnerCLM_apply, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm]
    ring
