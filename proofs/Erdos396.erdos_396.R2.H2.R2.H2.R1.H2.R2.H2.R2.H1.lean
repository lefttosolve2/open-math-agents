import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2

/-! Doubling before division by a positive integer raises the quotient by at most one. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p j hp
  set m := p ^ j
  have hpos : 0 < m := Nat.pow_pos hp
  have hsplit : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hr : n % m < m := Nat.mod_lt n hpos
  have h2r : 2 * (n % m) < m * 2 := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2)
  have hdlt : (2 * (n % m)) / m < 2 := Nat.div_lt_of_lt_mul h2r
  have h2n : 2 * n = m * (2 * (n / m)) + 2 * (n % m) := by
    conv_lhs => rw [hsplit]
    rw [Nat.mul_add, Nat.mul_left_comm]
  have hdiv : (2 * n) / m = 2 * (n / m) + (2 * (n % m)) / m := by
    rw [h2n]
    exact Nat.mul_add_div hpos (2 * (n / m)) (2 * (n % m))
  rw [hdiv, Nat.add_sub_cancel_left]
  omega
