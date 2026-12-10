import OMAStatements.S_mo_116177

open OMA.S_mo_116177

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro y hy alpha ha
  filter_upwards [] with n
  intro theta
  simp only [H, Complex.re_sum, Complex.log_re]
  apply Finset.sum_le_sum
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  let z : ℂ := Complex.exp ((xi alpha n : ℂ) + (theta : ℂ) * Complex.I)
  let w : ℂ := Complex.exp (xi alpha n : ℂ)
  have hn : ‖z‖ = ‖w‖ := by
    simp [z, w, Complex.norm_exp]
  have he : 0 < Real.exp (xi alpha n) := Real.exp_pos _
  have hw : w = (Real.exp (xi alpha n) : ℂ) := by simpa [w] using (Complex.ofReal_exp (xi alpha n)).symm
  have hn2 : ‖z ^ k + ((k - 1 : ℕ) : ℂ)‖ ≤ Real.exp (xi alpha n) ^ k + (k - 1 : ℕ) := by
    calc
      ‖z ^ k + ((k - 1 : ℕ) : ℂ)‖ ≤ ‖z ^ k‖ + ‖((k - 1 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = Real.exp (xi alpha n) ^ k + (k - 1 : ℕ) := by simp [norm_pow, hn, hw, abs_of_pos he]
  have hright : ‖w ^ k + ((k - 1 : ℕ) : ℂ)‖ = Real.exp (xi alpha n) ^ k + (k - 1 : ℕ) := by
    rw [hw, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real]
    exact abs_of_nonneg (by positivity)
  change Real.log ‖z ^ k + ((k - 1 : ℕ) : ℂ)‖ ≤ Real.log ‖w ^ k + ((k - 1 : ℕ) : ℂ)‖
  rw [hright]
  by_cases hz : ‖z ^ k + ((k - 1 : ℕ) : ℂ)‖ = 0
  · rw [hz, Real.log_zero]
    apply Real.log_nonneg
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst k
      simp [norm_pow, z] at hz
    have : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    linarith [pow_pos he k]
  · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hn2

