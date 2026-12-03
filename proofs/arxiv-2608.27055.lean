import OMAStatements.S_arxiv_2608_27055

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  let u := P x - Q x
  have hp : P u = u := by simp [u, hPP, hPQ]
  have hq : Q u = 0 := by simp [u, hQP, hQQ]
  have h₀ : ⟪Q x, u⟫_ℝ = 0 := by rw [hQ, hq, inner_zero_right]
  have hh : ⟪u, (P - Q) y⟫_ℝ = ⟪y, u⟫_ℝ := by
    change ⟪u, P y - Q y⟫_ℝ = _
    rw [inner_sub_right, ← hP, ← hQ, hp, hq, inner_zero_left, sub_zero, real_inner_comm]
  change ‖P x - y‖ ^ 2 - ‖Q x - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, (P - Q) y⟫_ℝ
  rw [show P x - y = (Q x - y) + u by dsimp [u]; abel,
    norm_add_sq_real, inner_sub_left, h₀, hh]
  ring
