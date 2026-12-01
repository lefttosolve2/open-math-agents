import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H1 := by
  intro n p j hp hle
  set q := n / p
  set r := n % p
  have hn : n = p * q + r := (Nat.div_add_mod n p).symm
  have hr : r < p := Nat.mod_lt n hp
  set b := q % p ^ j
  set a := q / p ^ j
  have hq : q = p ^ j * a + b := (Nat.div_add_mod q (p ^ j)).symm
  have hsum : p * b + r < p ^ (j + 1) := by
    have hb : b < p ^ j := Nat.mod_lt q (Nat.pow_pos hp)
    calc
      p * b + r < p * b + p := Nat.add_lt_add_left hr _
      _ = p * (b + 1) := by ring
      _ ≤ p * p ^ j := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hb)
      _ = p ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hn2 : n = p ^ (j + 1) * a + (p * b + r) := by
    calc
      n = p * q + r := hn
      _ = p * (p ^ j * a + b) + r := by rw [hq]
      _ = p * (p ^ j * a) + (p * b + r) := by
        rw [Nat.mul_add, Nat.add_assoc]
      _ = (p * p ^ j) * a + (p * b + r) := by rw [Nat.mul_assoc]
      _ = p ^ (j + 1) * a + (p * b + r) := by
        rw [Nat.pow_succ, Nat.mul_comm p (p ^ j)]
  have hmod : n % p ^ (j + 1) = p * b + r := by
    rw [hn2, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hsum
  calc
    p ^ (j + 1) = p * p ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ p * (2 * b) := Nat.mul_le_mul_left p hle
    _ = 2 * (p * b) := by ring
    _ ≤ 2 * (p * b + r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ r)
    _ = 2 * (n % p ^ (j + 1)) := by rw [hmod]
