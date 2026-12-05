import OMAStatements.S_mo_109471

-- Problem: mo-109471
-- Upstream: formal-conjectures statements/mo-109471.lean (declaration OMA.S_mo_109471.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The projection onto b is orthogonal to the residual; Pythagoras.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  dsimp only
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨h1, fun hx => ?_⟩
  have h0 : inner ℝ ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b) = 0 := by
    rw [real_inner_smul_left, inner_sub_right, hx, h1, sub_self, mul_zero]
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [show (c / ‖b‖ ^ 2) • b + (x - (c / ‖b‖ ^ 2) • b) = x by abel] at h3
  linear_combination h3
