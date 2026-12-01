import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro c p j hp hlt
  set m := p ^ j
  have hm : 0 < m := Nat.pow_pos hp
  set a := c / m
  set r := c % m
  have hc : c = m * a + r := (Nat.div_add_mod c m).symm
  have hr : r < m := Nat.mod_lt c hm
  by_contra hsmall
  push Not at hsmall
  have h2c : 2 * c = m * (2 * a) + 2 * r := by
    calc
      2 * c = 2 * (m * a + r) := by rw [hc]
      _ = 2 * (m * a) + 2 * r := Nat.mul_add 2 (m * a) r
      _ = m * (2 * a) + 2 * r := by rw [Nat.mul_left_comm]
  have hdiv : (2 * c) / m = 2 * a := by
    rw [h2c, Nat.mul_add_div hm, Nat.div_eq_of_lt hsmall, Nat.add_zero]
  have : 2 * (c / m) < (2 * c) / m := hlt
  rw [show c / m = a from rfl, hdiv] at this
  exact lt_irrefl _ this
