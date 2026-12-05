import OMAStatements.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have ht := Real.sin_sq_add_cos_sq t
  have hh := Real.sin_sq_add_cos_sq θ
  have hx : (fun u => deriv (fun s => Real.sin s*Real.cos θ) u) =
      (fun u => Real.cos u*Real.cos θ) := by
    funext u
    simp
  have hy : (fun u => deriv (fun s => Real.sin s*Real.sin θ) u) =
      (fun u => Real.cos u*Real.sin θ) := by
    funext u
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sin t), sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  · simp
  · simp
  · rw [hx]; simp
  · rw [hy]; simp
  · simp