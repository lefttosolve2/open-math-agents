import OMAStatements.S_arxiv_2608_27055

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  simp only [LinearMap.sub_apply, norm_sub_sq_real]
  have h1 : inner ℝ (P x) (P x) = inner ℝ (P x) x := by
    rw [hP, hPP, real_inner_comm]
  have h2 : inner ℝ (Q x) (Q x) = inner ℝ (Q x) x := by
    rw [hQ, hQQ, real_inner_comm]
  have h3 : inner ℝ (P x) (Q x) = inner ℝ (Q x) x := by
    rw [hP, hPQ, real_inner_comm]
  have h4 : inner ℝ (P x) (P y) = inner ℝ (P x) y := by
    rw [hP, hPP, ← hP]
  have h5 : inner ℝ (P x) (Q y) = inner ℝ (Q x) y := by
    rw [hP, hPQ, ← hQ]
  have h6 : inner ℝ (Q x) (P y) = inner ℝ (Q x) y := by
    rw [hQ, hQP, ← hQ]
  have h7 : inner ℝ (Q x) (Q y) = inner ℝ (Q x) y := by
    rw [hQ, hQQ, ← hQ]
  have hPnorm : ‖P x‖ ^ 2 = inner ℝ (P x) (P x) := (real_inner_self_eq_norm_sq (P x)).symm
  have hQnorm : ‖Q x‖ ^ 2 = inner ℝ (Q x) (Q x) := (real_inner_self_eq_norm_sq (Q x)).symm
  simp only [inner_sub_left, inner_sub_right, hPnorm, hQnorm, h1, h2, h3, h4, h5, h6, h7]
  ring
