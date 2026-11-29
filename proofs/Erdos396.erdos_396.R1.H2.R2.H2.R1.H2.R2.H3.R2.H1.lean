import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

/-!
The gap between the quotient of twice a number and twice the quotient is 0 or 1.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hm : 0 < p ^ j := Nat.pow_pos hp
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hm
  have h := Nat.div_add_mod n (p ^ j)
  have hsplit : 2 * n = 2 * (n % p ^ j) + (2 * (n / p ^ j)) * p ^ j := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by
          conv_lhs => rw [← h]
      _ = 2 * (n % p ^ j) + (2 * (n / p ^ j)) * p ^ j := by ring
  have hquot : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [hsplit, Nat.add_mul_div_right _ _ hm]
  have hsmall : (2 * (n % p ^ j)) / p ^ j ≤ 1 := by
    have hlt : 2 * (n % p ^ j) < p ^ j * 2 := by
      rw [Nat.mul_comm]
      omega
    have hdiv : (2 * (n % p ^ j)) / p ^ j < 2 := Nat.div_lt_of_lt_mul hlt
    omega
  omega
