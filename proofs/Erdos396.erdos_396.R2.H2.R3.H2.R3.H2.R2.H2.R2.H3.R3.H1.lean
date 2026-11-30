import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3.H1
-- Credit: @LK46DPA

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H1 := by
  intro n p j hp h
  have hr : (n / p) % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp j)
  have hm : n % p < p := Nat.mod_lt _ hp
  have hlt : p * ((n / p) % p ^ j) + n % p < p ^ (j + 1) := by
    rw [pow_succ']
    nlinarith
  have heq : n = p ^ (j + 1) * ((n / p) / p ^ j) + (p * ((n / p) % p ^ j) + n % p) := by
    have h1 := Nat.div_add_mod (n / p) (p ^ j)
    have h2 := Nat.div_add_mod n p
    rw [pow_succ']
    nlinarith
  have hmod : n % p ^ (j + 1) = p * ((n / p) % p ^ j) + n % p := by
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  calc
    p ^ (j + 1) = p * p ^ j := pow_succ' p j
    _ ≤ p * (2 * ((n / p) % p ^ j)) := Nat.mul_le_mul_left p h
    _ = 2 * (p * ((n / p) % p ^ j)) := by ring
    _ ≤ 2 * (p * ((n / p) % p ^ j) + n % p) := by omega
    _ = 2 * (n % p ^ (j + 1)) := by rw [hmod]
