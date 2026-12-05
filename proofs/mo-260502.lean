import OMAStatements.S_mo_260502

-- Problem: mo-260502
-- Upstream: formal-conjectures statements/mo-260502.lean (declaration OMA.S_mo_260502.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each term has norm |c n| because |exp(i t)| = 1, so norm_tsum_le_tsum_norm bounds the sum; the a.e. version follows by filter_upwards.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have key : ∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have e : ∀ n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
      intro n; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs : Summable (fun n : ℤ => ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [e] using hc
    exact (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr e))
  refine ⟨key, fun f hf => ?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact key x
