import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro C
  refine ⟨2 ^ (C + 2 ^ 12), ?_⟩
  intro T hT
  let N := Nat.log 2 T
  have hN : C + 2 ^ 12 ≤ N := Nat.le_log_of_pow_le (by decide) hT
  let m := Nat.log 2 N
  have hm : 12 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 12 ≤ N)
  have quad (i : ℕ) (hi : 12 ≤ i) : (i + 1) * (4 * (i + 1)) ≤ 2 ^ i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_self_le_mul_self hi]
  let k := m + 1
  have hk : N + 1 ≤ 2 ^ k := Nat.lt_pow_succ_log_self (by decide) N
  have hc : C ≤ 2 ^ k := by omega
  refine ⟨4 * k, ?_, ?_⟩
  · calc
      N ^ (4 * k) ≤ (2 ^ k) ^ (4 * k) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (k * (4 * k)) := (pow_mul ..).symm
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) ((quad m hm).trans
        (Nat.pow_log_le_self 2 (by omega : N ≠ 0)))
      _ ≤ T := Nat.pow_log_le_self 2 (by
        have : 0 < (2 : ℕ) ^ (C + 2 ^ 12) := by positivity
        omega)
  · calc
      C * (N + 1) * 2 ^ (4 * k) ≤ (2 ^ k * 2 ^ k) * 2 ^ (4 * k) := by gcongr
      _ = ((2 * 2) * 2 ^ 4) ^ k := by rw [mul_pow, mul_pow, pow_mul]
      _ ≤ (3 ^ 4) ^ k := Nat.pow_le_pow_left (by decide) _
      _ = 3 ^ (4 * k) := (pow_mul ..).symm
