import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro h a ha M
  have hmono : StrictMono a := OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha
  obtain ⟨K, hK⟩ := h a ha (2 * M)
  filter_upwards [eventually_ge_atTop (2 ^ K)] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn
  set k := Nat.log 2 n
  have hKk : K ≤ k := (Nat.le_log_iff_pow_le (by norm_num) hnpos.ne').mpr hn
  have hlow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hnpos.ne'
  have hhigh : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hstep : 2 * M * 2 ^ k ≤ a (2 ^ k) := hK k hKk
  have hamono : a (2 ^ k) ≤ a n := hmono.monotone hlow
  have hmul : M * n ≤ 2 * M * 2 ^ k := by
    have h2 : n ≤ 2 * 2 ^ k := by
      rw [pow_succ, mul_comm] at hhigh
      omega
    calc
      M * n ≤ M * (2 * 2 ^ k) := Nat.mul_le_mul_left M h2
      _ = 2 * M * 2 ^ k := by ring
  exact le_trans hmul (le_trans hstep hamono)
