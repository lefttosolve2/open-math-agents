import OMAStatements.S_mo_359739

open OMA.S_mo_359739 in
theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero =>
    simp [u]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hu1 : (1 : ℝ) ≤ u k := by linarith
    have hu0 : (0 : ℝ) ≤ u k := by linarith
    have hexp := Real.sum_le_exp_of_nonneg hu0 3
    norm_num [Finset.sum_range_succ] at hexp
    have hstep : u (k + 1) = Real.exp (u k) - 1 := rfl
    rw [hstep]
    push_cast
    nlinarith
