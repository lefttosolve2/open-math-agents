import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  set q := n / p ^ j with hq
  set r := n % p ^ j with hr
  have hn : n = p ^ j * q + r := by rw [hq, hr]; exact (Nat.div_add_mod n (p ^ j)).symm
  have hr2 : r < p ^ j := Nat.mod_lt n hpj
  have h2n : 2 * n = p ^ j * (2 * q) + 2 * r := by rw [hn]; ring
  have hdiv : (2 * n) / p ^ j = 2 * q + (2 * r) / p ^ j := by
    rw [h2n, add_comm, Nat.add_mul_div_left (2 * r) (2 * q) hpj]; ring
  rw [hdiv, hq]
  by_cases h : p ^ j ≤ 2 * r
  · have h1 : (2 * r) / p ^ j = 1 := by
      rw [Nat.div_eq_iff hpj]
      omega
    rw [h1]
    omega
  · have h0 : (2 * r) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    omega

