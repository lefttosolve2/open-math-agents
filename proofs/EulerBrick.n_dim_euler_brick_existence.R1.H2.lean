import OMAReductions.R_EulerBrick_n_dim_euler_brick_existence_R1

theorem OMA.solution : OMA.R_EulerBrick_n_dim_euler_brick_existence_R1.H2 := by
  intro m t ht hpair
  let f : Fin (m + 3) → ℚ := fun i => (t i ^ 2 - 1) / (2 * t i)
  let x : Fin (m + 4) → ℚ := fun i =>
    if h : i.val < m + 3 then f ⟨i.val, h⟩ else 1
  have hf_pos : ∀ i : Fin (m + 3), 0 < f i := fun i =>
    div_pos (by nlinarith [ht i]) (by linarith [ht i])
  have hf_sq : ∀ i : Fin (m + 3), IsSquare (f i ^ 2 + 1 ^ 2) := by
    intro i
    refine ⟨(t i ^ 2 + 1) / (2 * t i), ?_⟩
    have hti : t i ≠ 0 := by linarith [ht i]
    dsimp only [f]
    field_simp [hti]
    ring
  refine ⟨x, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs with h
    · exact hf_pos ⟨i.val, h⟩
    · norm_num
  · intro i j hij
    dsimp only [x]
    by_cases hi : i.val < m + 3 <;> by_cases hj : j.val < m + 3
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val, hi⟩ : Fin (m + 3)) ≠ ⟨j.val, hj⟩ := by
        intro heq
        exact hij (Fin.ext (Fin.mk.inj heq))
      exact hpair hne
    · simp only [hi, hj, ↓reduceDIte]
      exact hf_sq ⟨i.val, hi⟩
    · simp only [hi, hj, ↓reduceDIte]
      rw [add_comm]
      exact hf_sq ⟨j.val, hj⟩
    · exfalso
      apply hij
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega
