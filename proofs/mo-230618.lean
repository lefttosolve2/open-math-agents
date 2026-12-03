import OMAStatements.S_mo_230618
import Mathlib

/-!
The extension is a polynomial expression in `x` built from the inner product, hence smooth, and
on the unit sphere the scalar `(1 + ⟪x, x⟫) / 2` equals one. Its derivative at `x` in the direction
`u` is `⟪x, u⟫ e - ⟪e, x⟫ u - ⟪e, u⟫ x`, and pairing with `v` and symmetrizing leaves
`-2 ⟪e, x⟫ ⟪u, v⟫`.
-/

open scoped InnerProductSpace in
private lemma fderiv_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x u : E) :
    fderiv ℝ (OMA.S_mo_230618.extension e) x u =
      ((1 / 2 : ℝ) * (⟪x, u⟫_ℝ + ⟪u, x⟫_ℝ)) • e -
        (⟪e, x⟫_ℝ • u + (⟪e, u⟫_ℝ + ⟪(0 : E), x⟫_ℝ) • x) := by
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) e x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  have h3 := (((h1.const_add 1).const_mul (1 / 2 : ℝ)).smul_const e).sub
    (h2.smul (hasFDerivAt_id (𝕜 := ℝ) x))
  have h4 : HasFDerivAt (OMA.S_mo_230618.extension e) _ x := h3
  rw [h4.fderiv]
  rfl

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun x : E => ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x)
    exact ((contDiff_const.mul (contDiff_const.add (contDiff_id.inner ℝ contDiff_id))).smul
      contDiff_const).sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)
  · intro x hx
    have h : ((1 : ℝ) / 2 * (1 + 1)) = 1 := by norm_num
    unfold OMA.S_mo_230618.extension
    rw [hx, h, one_smul]
  · intro x u v
    rw [fderiv_extension, fderiv_extension]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_zero_left]
    rw [real_inner_comm x u, real_inner_comm x v, real_inner_comm e u]
    ring
