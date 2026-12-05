import OMAStatements.S_mo_32798

theorem OMA.solution : type_of% @OMA.S_mo_32798.main := by
  intro V P _ _ _ x y ε μ hε hμ
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hlt : ε * μ < 1 := by nlinarith
  have hne : (1 - ε * μ) ≠ 0 := by linarith
  refine ⟨AffineMap.lineMap x y (ε * (1 - μ) / (1 - ε * μ)), ?_⟩
  ext p
  apply vsub_left_injective x
  dsimp only
  simp only [AffineMap.comp_apply, AffineMap.homothety_apply, AffineMap.lineMap_apply,
    vadd_vsub, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
  rw [← vsub_sub_vsub_cancel_right p y x]
  match_scalars <;> field_simp <;> ring
