import OMAStatements.S_mo_363689
import Mathlib

namespace Mo363689

open OMA.S_mo_363689

theorem hns (x y : ℚ) (h1 : y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + (-1) * x ^ 2 + 8 * x + (-6))
    (h2 : 1 * y ≠ 3 * x ^ 2 + 2 * (-1) * x + 8) : W.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  exact ⟨h1, Or.inl h2⟩

theorem main' : W.Δ ≠ 0 ∧
    ∃ (ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8)) (h₁ : W.toAffine.Nonsingular 1 1)
      (h₂ : W.toAffine.Nonsingular 1 (-2)) (h₃ : W.toAffine.Nonsingular 35 188)
      (h₄ : W.toAffine.Nonsingular 35 (-223)),
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ ht = 0 ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₁ =
        WeierstrassCurve.Affine.Point.some _ _ h₄ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₂ =
        WeierstrassCurve.Affine.Point.some _ _ h₃ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₃ =
        WeierstrassCurve.Affine.Point.some _ _ h₂ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₄ =
        WeierstrassCurve.Affine.Point.some _ _ h₁ := by
  have ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8) := hns _ _ (by norm_num) (by norm_num)
  have h₁ : W.toAffine.Nonsingular 1 1 := hns _ _ (by norm_num) (by norm_num)
  have h₂ : W.toAffine.Nonsingular 1 (-2) := hns _ _ (by norm_num) (by norm_num)
  have h₃ : W.toAffine.Nonsingular 35 188 := hns _ _ (by norm_num) (by norm_num)
  have h₄ : W.toAffine.Nonsingular 35 (-223) := hns _ _ (by norm_num) (by norm_num)
  refine ⟨?_, ht, h₁, h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, W]
    norm_num
  · apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, W]
    norm_num
  · have e := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := ht) (h₂ := h₁) (by norm_num)
    rw [e, WeierstrassCurve.Affine.Point.some.injEq]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.toAffine, W]
    norm_num
  · have e := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := ht) (h₂ := h₂) (by norm_num)
    rw [e, WeierstrassCurve.Affine.Point.some.injEq]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.toAffine, W]
    norm_num
  · have e := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := ht) (h₂ := h₃) (by norm_num)
    rw [e, WeierstrassCurve.Affine.Point.some.injEq]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.toAffine, W]
    norm_num
  · have e := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := ht) (h₂ := h₄) (by norm_num)
    rw [e, WeierstrassCurve.Affine.Point.some.injEq]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.toAffine, W]
    norm_num

end Mo363689

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := Mo363689.main'
