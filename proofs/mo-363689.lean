import OMAStatements.S_mo_363689

open OMA.S_mo_363689 WeierstrassCurve WeierstrassCurve.Affine

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
    norm_num [Affine.nonsingular_iff', Affine.equation_iff, W]
  have h₁ : W.toAffine.Nonsingular 1 1 := by
    norm_num [Affine.nonsingular_iff', Affine.equation_iff, W]
  have h₂ : W.toAffine.Nonsingular 1 (-2) := by
    norm_num [Affine.nonsingular_iff', Affine.equation_iff, W]
  have h₃ : W.toAffine.Nonsingular 35 188 := by
    norm_num [Affine.nonsingular_iff', Affine.equation_iff, W]
  have h₄ : W.toAffine.Nonsingular 35 (-223) := by
    norm_num [Affine.nonsingular_iff', Affine.equation_iff, W]
  refine ⟨hΔ, ht, h₁, h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Point.add_def, Point.add, dif_pos]
    norm_num [Affine.negY, W]
  all_goals
    rw [Point.add_some (by norm_num)]
    norm_num [Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
      Affine.slope, W]
