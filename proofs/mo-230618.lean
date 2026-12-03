import OMAStatements.S_mo_230618

open OMA.S_mo_230618
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · unfold extension
    have hi : ContDiff ℝ ⊤ (fun x : E => x) := contDiff_id
    have h₁ₐ : ContDiff ℝ ⊤ (fun _ : E => (1 : ℝ)) := contDiff_const
    have h₁_b : ContDiff ℝ ⊤ (fun _ : E => (1 / 2 : ℝ)) := contDiff_const
    have h₁ := (h₁_b.mul (h₁ₐ.add (hi.inner ℝ hi))).smul
      (contDiff_const : ContDiff ℝ ⊤ fun _ : E => e)
    have h₂ := ((contDiff_const : ContDiff ℝ ⊤ fun _ : E => e).inner ℝ hi).smul hi
    exact h₁.sub h₂
  · intro x hx
    unfold extension
    rw [hx, show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num, one_smul]
  · intro x u v
    let I : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    have hI : HasFDerivAt (fun y : E => y) I x := hasFDerivAt_id x
    have he : HasFDerivAt (fun _ : E => e) 0 x := hasFDerivAt_const (𝕜 := ℝ) e x
    have h₁ := (((hI.inner ℝ hI).const_add (1 : ℝ)).const_smul (1 / 2 : ℝ)).smul_const e
    have h₂ := (he.inner ℝ hI).smul hI
    have hd := (h₁.sub h₂).fderiv
    change fderiv ℝ (extension e) x = _ at hd
    rw [hd]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, I, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      Prod.fst, Prod.snd,
      inner_zero_left, inner_zero_right, zero_add, add_zero, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    have hux : ⟪u, x⟫_ℝ = ⟪x, u⟫_ℝ := real_inner_comm _ _
    have hvx : ⟪v, x⟫_ℝ = ⟪x, v⟫_ℝ := real_inner_comm _ _
    have hue : ⟪u, e⟫_ℝ = ⟪e, u⟫_ℝ := real_inner_comm _ _
    simp only [hux, hvx, hue]
    ring
