import OMAStatements.S_mo_258384

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_258384.main := by
  intro n K F α _ _ _ hα hmono x₁ hx₁ x₂ hx₂ h1 h2
  have hm := hmono x₁ hx₁ x₂ hx₂
  have hi1 := h1 x₂ hx₂
  have hi2 := h2 x₁ hx₁
  have hsum : @inner ℝ _ _ (x₁ - x₂) (F x₁ - F x₂) =
      -(@inner ℝ _ _ (F x₁) (x₂ - x₁) + @inner ℝ _ _ (F x₂) (x₁ - x₂)) := by
    have h1' : @inner ℝ _ _ (F x₁) (x₂ - x₁) = -@inner ℝ _ _ (x₁ - x₂) (F x₁) := by
      rw [real_inner_comm, ← neg_sub x₁ x₂, inner_neg_left]
    have h2' : @inner ℝ _ _ (F x₂) (x₁ - x₂) = @inner ℝ _ _ (x₁ - x₂) (F x₂) :=
      real_inner_comm _ _
    rw [inner_sub_right, h1', h2']
    ring
  have hle0 : α * ‖x₁ - x₂‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖x₁ - x₂‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
