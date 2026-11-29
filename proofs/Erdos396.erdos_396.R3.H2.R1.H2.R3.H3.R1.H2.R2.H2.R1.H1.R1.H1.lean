import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1

/- An upper-half base-p digit gives a carry: split m mod p^(r+1) as
m mod p^r + p^r * (digit r of m), then scale the digit bound by p^r. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro p m r h
  rw [pow_succ, Nat.mod_mul]
  calc p ^ r * p ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (m / p ^ r % p)) := by ring
    _ ≤ 2 * (m % p ^ r + p ^ r * (m / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
