import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 := by
  intro n A B i k
  have key : ∀ a b c d : Fin n,
      (if b = c ∧ d = k ∧ i = a then (1 : ℚ) else 0) * (A a b * B c d)
        = if d = k then (if b = c then (if i = a then A a b * B c d else 0) else 0) else 0 := by
    intro a b c d
    by_cases h1 : i = a <;> by_cases h2 : b = c <;> by_cases h3 : d = k <;> simp [h1, h2, h3]
  have step : ∀ a b : Fin n,
      ∑ c : Fin n, ∑ d : Fin n,
        (if b = c ∧ d = k ∧ i = a then (1 : ℚ) else 0) * (A a b * B c d)
        = if i = a then A a b * B b k else 0 := by
    intro a b
    simp only [key, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, step]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
