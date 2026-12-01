import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  intro h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop 3] with x hx hx3
  obtain ⟨j, s, hj0, hjle, hs0, hsle, hsdvd, hsq, hprime⟩ := hx
  have hlog_ge : (Nat.log 3 x : ℝ) ≤ Real.log (x : ℝ) := by
    have hpow : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 (by omega)
    have hpow_r : (3 : ℝ) ^ Nat.log 3 x ≤ (x : ℝ) := by exact_mod_cast hpow
    have h1 : Real.log ((3 : ℝ) ^ Nat.log 3 x) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at h1
    have hlog3 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
      have hexp : Real.exp 1 ≤ (3 : ℝ) := by
        have h := Real.exp_one_lt_d9
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h2
    have hmul := mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg (Nat.log 3 x))
    linarith
  have hpow_le_floor : (Nat.log 3 x) ^ A ≤ ⌊Real.log (x : ℝ) ^ A⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (((Nat.log 3 x) ^ A : ℕ) : ℝ) = (Nat.log 3 x : ℝ) ^ A := by push_cast; rfl
    rw [h1]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_ge A
  let p : ℕ := (x + j) / s
  have hsp : s * p = x + j := Nat.mul_div_cancel' hsdvd
  have hsp_lt : s < p := by
    have h1 : s * s < s * p := by
      rw [hsp, ← sq]
      exact hsq
    exact Nat.lt_of_mul_lt_mul_left h1
  refine ⟨p, s, hprime, hs0, hsp_lt, le_trans hsle hpow_le_floor, ?_, ?_⟩
  · omega
  · have hjl : j ≤ ⌊Real.log (x : ℝ) ^ A⌋₊ := le_trans hjle hpow_le_floor
    omega
