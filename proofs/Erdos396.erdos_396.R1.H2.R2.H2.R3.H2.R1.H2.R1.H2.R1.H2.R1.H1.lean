import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @diesimones
-- H1 := ∀ p n j : ℕ, 0 < p →     (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

lemma oma_term (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have hr := Nat.mod_lt n hq
  have e : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    have := Nat.div_add_mod n q
    nlinarith
  rw [e, Nat.add_mul_div_left _ _ hq]
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  exact oma_term n (p ^ j) (Nat.pow_pos hp)


