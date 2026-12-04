import OMAStatements.S_mo_181824

-- Problem: mo-181824
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a-b) x) := by
    intro x; rw [inner_sub_left]; constructor <;> intro h <;> linarith
  have hn : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hx : ‖(‖a - b‖⁻¹ : ℝ) • (a - b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
  have hi : inner ℝ (a - b) ((‖a - b‖⁻¹ : ℝ) • (a - b)) = ‖a - b‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have hk := (key ((‖a - b‖⁻¹ : ℝ) • (a - b))).2 (by rw [hi]; exact hn)
  refine ⟨key, ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), hx, hk⟩, ⟨-((‖a - b‖⁻¹ : ℝ) • (a - b)), by rw [norm_neg]; exact hx, ?_⟩⟩
  rw [inner_neg_right, inner_neg_right]; linarith
