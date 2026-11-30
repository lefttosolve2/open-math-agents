import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1

private theorem digit_lift {p m r : ℕ} (hp : 0 < p) (h : p ≤ 2 * (m / p ^ r % p)) :
    p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
  have hpow : 0 < p ^ (r + 1) := Nat.pow_pos hp
  have hr : 0 < p ^ r := Nat.pow_pos hp
  set t := m % p ^ (r + 1) with ht_def
  have ht_lt : t < p ^ (r + 1) := Nat.mod_lt _ hpow
  have hsplit : m / p ^ r = p * (m / p ^ (r + 1)) + t / p ^ r := by
    have hm0 : m = p ^ (r + 1) * (m / p ^ (r + 1)) + t := by
      simpa [ht_def] using (Nat.div_add_mod m (p ^ (r + 1))).symm
    have hm : m = p ^ r * (p * (m / p ^ (r + 1))) + t := by
      calc
        m = p ^ (r + 1) * (m / p ^ (r + 1)) + t := hm0
        _ = (p ^ r * p) * (m / p ^ (r + 1)) + t := by rw [pow_succ]
        _ = p ^ r * (p * (m / p ^ (r + 1))) + t := by rw [mul_assoc]
    conv_lhs => rw [hm]
    rw [Nat.mul_add_div hr]
  have hb_lt : t / p ^ r < p := by
    have : t < p ^ r * p := by simpa [pow_succ] using ht_lt
    exact Nat.div_lt_of_lt_mul this
  have hb : (m / p ^ r) % p = t / p ^ r := by
    rw [hsplit, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
  have hdigit : p ≤ 2 * (t / p ^ r) := by simpa [hb] using h
  calc
    p ^ (r + 1) = p * p ^ r := by rw [pow_succ']
    _ ≤ 2 * (t / p ^ r) * p ^ r := Nat.mul_le_mul_right _ hdigit
    _ = 2 * ((t / p ^ r) * p ^ r) := by rw [mul_assoc]
    _ ≤ 2 * t := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro n p i s hp hi_p hi_n hdiv hdigit
  set m := (n - i) / p with hm_def
  have hn : n = p * m + i := by
    have hsub : n - i + i = n := Nat.sub_add_cancel hi_n
    have hmul : (n - i) / p * p = n - i := Nat.div_mul_cancel hdiv
    calc
      n = n - i + i := hsub.symm
      _ = (n - i) / p * p + i := by rw [hmul]
      _ = p * m + i := by rw [mul_comm]
  have hhalf : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) :=
    digit_lift hp (by simpa [hm_def] using hdigit)
  set t := m % p ^ (s + 1) with ht_def
  have ht_lt : t < p ^ (s + 1) := Nat.mod_lt _ (Nat.pow_pos hp)
  have ht : p ^ (s + 1) ≤ 2 * t := by simpa [ht_def] using hhalf
  have hlt : p * t + i < p ^ (s + 2) := by
    have hsucc : t + 1 ≤ p ^ (s + 1) := Nat.succ_le_of_lt ht_lt
    have : p * t + p ≤ p ^ (s + 2) := by
      calc
        p * t + p = p * (t + 1) := by rw [Nat.mul_succ]
        _ ≤ p * p ^ (s + 1) := Nat.mul_le_mul_left _ hsucc
        _ = p ^ (s + 2) := by rw [← pow_succ']
    omega
  have hrem : n % p ^ (s + 2) = p * t + i := by
    have hm0 : m = p ^ (s + 1) * (m / p ^ (s + 1)) + t := by
      simpa [ht_def] using (Nat.div_add_mod m (p ^ (s + 1))).symm
    have hn' : n = p ^ (s + 2) * (m / p ^ (s + 1)) + (p * t + i) := by
      calc
        n = p * m + i := hn
        _ = p * (p ^ (s + 1) * (m / p ^ (s + 1)) + t) + i := by
          conv_lhs => rw [hm0]
        _ = p * (p ^ (s + 1) * (m / p ^ (s + 1))) + (p * t + i) := by
          rw [Nat.mul_add, add_assoc]
        _ = p ^ (s + 2) * (m / p ^ (s + 1)) + (p * t + i) := by
          rw [← mul_assoc, ← pow_succ']
    rw [hn', add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  calc
    p ^ (s + 2) = p * p ^ (s + 1) := by rw [pow_succ']
    _ ≤ p * (2 * t) := Nat.mul_le_mul_left _ ht
    _ = 2 * (p * t) := by rw [mul_left_comm]
    _ ≤ 2 * (p * t + i) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = 2 * (n % p ^ (s + 2)) := by rw [hrem]
