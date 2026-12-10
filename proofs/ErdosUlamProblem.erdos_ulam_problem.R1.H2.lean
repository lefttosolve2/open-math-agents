import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R1

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H2 := by
  rintro k T h P ⟨p, hp, hP₀, hP₁⟩ Q ⟨q, hq, hQ₀, hQ₁⟩
  obtain ⟨c, a, b, hx, hy⟩ := h p hp q hq
  refine ⟨|c * (a ^ 2 + k * b ^ 2)|, ?_⟩
  have ex : (p.1 : ℝ) - q.1 = (c : ℝ) * (a ^ 2 - (k : ℝ) * b ^ 2) := by
    exact_mod_cast hx
  have ey : (p.2 : ℝ) - q.2 = 2 * (c : ℝ) * a * b := by exact_mod_cast hy
  push_cast
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hP₀, hQ₀, hP₁, hQ₁]
  simp only [Real.dist_eq, sq_abs, ← sub_mul, ex, ey]
  linear_combination (2 * (c : ℝ) * a * b) ^ 2 * Real.sq_sqrt (Nat.cast_nonneg k)
