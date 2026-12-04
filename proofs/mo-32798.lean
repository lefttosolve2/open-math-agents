import OMAStatements.S_mo_32798
open OMA.S_mo_32798

theorem OMA.solution : type_of% @OMA.S_mo_32798.main := by
  intro V P _ _ _ x y ε μ hε hμ
  have hne : 1 - ε * μ ≠ 0 := by
    have hprod : ε * μ < 1 :=
      (mul_lt_mul_of_pos_right hε.2 hμ.1).trans_le (by simpa using hμ.2.le)
    linarith
  let c : ℝ := ε * (1 - μ) / (1 - ε * μ)
  have hc : (1 - ε * μ) * c = ε * (1 - μ) := by
    dsimp [c]
    field_simp
  let z : P := (c • (y -ᵥ x : V)) +ᵥ x
  have hz : (z -ᵥ x : V) = c • (y -ᵥ x : V) := by
    simp [z]
  refine ⟨z, ?_⟩
  ext p
  apply (vsub_left_injective (p := x))
  dsimp only
  rw [AffineMap.comp_apply, AffineMap.homothety_apply, AffineMap.homothety_apply,
    AffineMap.homothety_apply]
  rw [vadd_vsub_assoc, vadd_vsub_assoc, vadd_vsub_assoc, vsub_self, add_zero]
  rw [← vsub_sub_vsub_cancel_right p y x, ← vsub_sub_vsub_cancel_right p z x, hz]
  have hc' : c - ε * μ * c = ε - ε * μ := by
    rw [sub_mul, one_mul, mul_sub, mul_one] at hc
    exact hc
  match_scalars <;> first | (ring; done) | linear_combination -hc'
