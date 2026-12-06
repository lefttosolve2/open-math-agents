import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro h a ha M
  obtain ⟨K, hK⟩ := h a ha (2 * M)
  have hmono : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; rw [ha.1, ha.2.1]; norm_num
    · have := (ha.2.2 (n + 1) (by omega)).1
      simpa using this
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  have hk1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hk2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hKk : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 := hK (Nat.log 2 n) hKk
  have h2 := hmono.monotone hk1
  have h3 : M * n ≤ M * 2 ^ (Nat.log 2 n + 1) := Nat.mul_le_mul_left M hk2.le
  rw [pow_succ] at h3
  calc M * n ≤ M * (2 ^ Nat.log 2 n * 2) := h3
    _ = 2 * M * 2 ^ Nat.log 2 n := by ring
    _ ≤ a (2 ^ Nat.log 2 n) := h1
    _ ≤ a n := h2
