import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop (1 : ℕ)] with x h h1
  obtain ⟨j, s, hj, hjle, hs, hsle, hdvd, hs2, hprime⟩ := h
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hpw : (3 : ℝ) ^ Nat.log 3 x ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (show x ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ Nat.log 3 x) hpw
  rw [Real.log_pow] at hl
  have hlogx : (Nat.log 3 x : ℝ) ≤ Real.log x := by
    calc
      (Nat.log 3 x : ℝ) ≤ (Nat.log 3 x : ℝ) * Real.log 3 := by
        simpa using mul_le_mul_of_nonneg_left hlog3 (by positivity : (0 : ℝ) ≤ Nat.log 3 x)
      _ ≤ _ := hl
  have hwidth : (Nat.log 3 x)^A ≤ ⌊Real.log x ^ A⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (by positivity) hlogx _
  let p := (x+j)/s
  have heq : s*p = x+j := Nat.mul_div_cancel' hdvd
  have hlt : s < p := by
    by_contra! h
    have hpp : s * p ≤ s * s := Nat.mul_le_mul_left _ h
    rw [heq, ← sq] at hpp
    omega
  exact ⟨p, s, hprime, hs, hlt, hsle.trans hwidth, by rw [heq]; omega, by rw [heq]; omega⟩
