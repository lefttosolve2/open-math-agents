import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro n p j hp
  set m := p ^ j
  have hm : 0 < m := Nat.pow_pos hp
  set a := n / m
  set r := n % m
  have hn : n = m * a + r := (Nat.div_add_mod n m).symm
  have hr : r < m := Nat.mod_lt n hm
  have h2 : 2 * n = m * (2 * a) + 2 * r := by
    calc
      2 * n = 2 * (m * a + r) := by rw [hn]
      _ = 2 * (m * a) + 2 * r := by rw [Nat.mul_add]
      _ = m * (2 * a) + 2 * r := by rw [Nat.mul_left_comm]
  constructor
  · intro hle
    have hrest : 2 * r - m < m := by
      have : 2 * r < 2 * m := Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2)
      omega
    have hsplit : 2 * n = (2 * r - m) + m * (2 * a + 1) := by
      have hr2 : 2 * r = m + (2 * r - m) := (Nat.add_sub_of_le hle).symm
      have hmul : m * (2 * a) + m = m * (2 * a + 1) := by
        conv_lhs => arg 2; rw [← Nat.mul_one m]
        rw [← Nat.mul_add]
      calc
        2 * n = m * (2 * a) + 2 * r := h2
        _ = m * (2 * a) + (m + (2 * r - m)) := by
          conv_lhs => arg 2; rw [hr2]
        _ = m * (2 * a) + m + (2 * r - m) := by rw [Nat.add_assoc]
        _ = m * (2 * a + 1) + (2 * r - m) := by rw [hmul]
        _ = (2 * r - m) + m * (2 * a + 1) := Nat.add_comm _ _
    rw [hsplit, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrest, Nat.zero_add]
  · intro hle
    by_contra hlt
    have hlt' : 2 * r < m := Nat.lt_of_not_ge hlt
    have hq : (2 * n) / m = 2 * a := by
      rw [h2, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt', Nat.zero_add]
    omega
