import OMAStatements.S_mo_230618

open OMA.S_mo_230618
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · unfold extension
    have hid : ContDiff ℝ ⊤ (id : E → E) := contDiff_id
    have hc : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) := hid.inner ℝ hid
    have hl : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ) := (innerSL ℝ e).contDiff
    fun_prop
  · intro x hx
    unfold extension
    rw [hx]
    norm_num
  · intro x u v
    have hid := hasFDerivAt_id (𝕜 := ℝ) x
    have hquad := ((hid.inner ℝ hid).const_add 1).const_smul (1 / 2 : ℝ)
    have hlinear := (innerSL ℝ e).hasFDerivAt (x := x)
    have hd := (hquad.smul_const e).sub (hlinear.smul hid)
    have hd' (w : E) : fderiv ℝ (extension e) x w =
        ⟪x, w⟫_ℝ • e - (⟪e, x⟫_ℝ • w + ⟪e, w⟫_ℝ • x) := by
      have h : HasFDerivAt (extension e) _ x := hd
      rw [h.fderiv]
      simp [fderivInnerCLM, real_inner_comm w x, ← add_mul]
      ring
    rw [hd' u, hd' v]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u x, real_inner_comm u e,
      real_inner_comm v x, real_inner_comm v e]
    ring
