import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  intro h k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨q, hq, hndvd, hexp⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨q, hq, hndvd, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (Real.exp ((m * q : ℕ) : ℝ)) < Real.log ((n : ℝ) ^ (m + 1)) :=
    Real.log_lt_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  have hmul : (m : ℝ) * (q : ℝ) < (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) := by
    have hrhs : (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) = ((m : ℝ) + 1) * Real.log (n : ℝ) := by
      field_simp
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hm_pos)
