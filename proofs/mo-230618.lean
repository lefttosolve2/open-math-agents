import OMAStatements.S_mo_230618
import Mathlib

open scoped InnerProductSpace in
theorem OMA.W252.aux230618.{u} : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E),
    ContDiff ℝ ⊤ (OMA.S_mo_230618.extension e) ∧
    (∀ x : E, ⟪x, x⟫_ℝ = 1 → OMA.S_mo_230618.extension e x = e - ⟪e, x⟫_ℝ • x) ∧
    ∀ x u v : E,
      ⟪fderiv ℝ (OMA.S_mo_230618.extension e) x u, v⟫_ℝ +
        ⟪u, fderiv ℝ (OMA.S_mo_230618.extension e) x v⟫_ℝ =
        -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ := by
  intro E _ _ e
  have hfun : OMA.S_mo_230618.extension e =
      fun x : E => ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    have h1 : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
    have h2 : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
    exact ((contDiff_const.mul (contDiff_const.add h1)).smul contDiff_const).sub
      (h2.smul contDiff_id)
  · intro x hx
    rw [hfun]
    simp only [hx]
    norm_num
  · intro x u v
    have hd : ∀ y : E, HasFDerivAt (OMA.S_mo_230618.extension e)
        ((((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (y, y)).comp
            ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))).smulRight e) -
          (⟪e, y⟫_ℝ • ContinuousLinearMap.id ℝ E +
            ((fderivInnerCLM ℝ (e, y)).comp
              ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))).smulRight y)) y := by
      intro y
      rw [hfun]
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (hasFDerivAt_id y))
      have h2 := ((hasFDerivAt_const e y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y))
      have h3 := (((h1.const_add 1).const_mul (1 / 2 : ℝ)).smul_const e)
      have h4 := h2.smul (hasFDerivAt_id (𝕜 := ℝ) y)
      exact h3.sub h4
    rw [(hd x).fderiv]
    simp [fderivInnerCLM_apply, inner_add_left, inner_sub_left, inner_smul_left,
      inner_add_right, inner_sub_right, inner_smul_right]
    simp only [real_inner_comm u x, real_inner_comm v x, real_inner_comm e u]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := OMA.W252.aux230618
