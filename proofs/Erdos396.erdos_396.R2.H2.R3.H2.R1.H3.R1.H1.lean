import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H1 := by
  intro n p i j hip hin hdvd
  have hp : 0 < p := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : (n - i) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
  rw [hdiv]
  have hpos : 0 < p ^ j := pow_pos hp j
  have hmod_lt : q % p ^ j < p ^ j := Nat.mod_lt q hpos
  have hn_eq : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
    have hdm := Nat.div_add_mod q (p ^ j)
    have hni : n = p * q + i := by omega
    rw [pow_succ']
    nlinarith
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ']
    have hle : q % p ^ j + 1 ≤ p ^ j := hmod_lt
    nlinarith
  rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
