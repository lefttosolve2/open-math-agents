import OMAStatements.S_mo_360638
open OMA.S_mo_360638 Filter

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hb : ∀ n, |orbit a x n| ≤ a^n*|x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      simp only [orbit, step]
      split_ifs with h
      · simp [mul_nonneg (pow_nonneg (le_of_lt ha) _) (abs_nonneg x)]
      · rw [abs_mul, abs_of_pos ha, pow_succ]
        nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr ih)]
  constructor
  · exact hb
  · apply squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n)
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by simpa [abs_of_pos ha] using ha1)).mul_const |x|