import OMAStatements.S_mo_363689
import Mathlib

lemma OMA.some_congr {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; rfl

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have hΔ : OMA.S_mo_363689.W.Δ ≠ 0 := by
    simp [OMA.S_mo_363689.W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have ht : OMA.S_mo_363689.W.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h1 : OMA.S_mo_363689.W.toAffine.Nonsingular 1 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h2 : OMA.S_mo_363689.W.toAffine.Nonsingular 1 (-2) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h3 : OMA.S_mo_363689.W.toAffine.Nonsingular 35 188 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h4 : OMA.S_mo_363689.W.toAffine.Nonsingular 35 (-223) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  refine ⟨hΔ, ht, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    norm_num [OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num)]
    apply OMA.some_congr
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num)]
    apply OMA.some_congr
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num)]
    apply OMA.some_congr
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num)]
    apply OMA.some_congr
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [OMA.S_mo_363689.W]
