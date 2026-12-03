import OMAStatements.S_mo_260502

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hb (x : ℝ) : ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∑' n : ℤ, ‖c n‖ := by
    have hn (n : ℤ) : ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
      simp [norm_mul, Complex.norm_exp]
    simpa only [hn] using norm_tsum_le_tsum_norm (f := fun n : ℤ => c n *
      Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) (by simpa only [hn] using hc)
  refine ⟨hb, fun f he => ?_⟩
  filter_upwards [he] with x hx
  rw [hx]; exact hb x
