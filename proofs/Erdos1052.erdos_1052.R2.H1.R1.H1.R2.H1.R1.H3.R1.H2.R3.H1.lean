import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H1 := by
  intro s p hp hd
  have hp2 : p ≠ 2 :=
    (even_two.pow_of_ne_zero (pow_ne_zero s two_ne_zero)).add_one.ne_two_of_dvd_nat hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd
  have h1 : s < 2 ^ s := s.lt_two_pow_self
  have h2 : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have h3 : p = 1 := by simpa using hk
    exact absurd h3 hp.ne_one
  · have h4 : 2 ^ (s + 1) ≤ k * 2 ^ (s + 1) := Nat.le_mul_of_pos_left _ hpos
    rw [hk]
    calc s ≤ 2 ^ (s + 1) := (h1.trans_le h2).le
      _ ≤ k * 2 ^ (s + 1) := h4
      _ ≤ k * 2 ^ (s + 1) + 1 := Nat.le_succ _
