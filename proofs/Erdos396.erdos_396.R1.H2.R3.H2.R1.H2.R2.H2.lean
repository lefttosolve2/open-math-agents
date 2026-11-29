import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2
-- Credit: @PaulRPeterson
-- Termwise: (2n)/q - 2(n/q) = (2 (n % q))/q, which is 1 if q ≤ 2 (n % q) and 0 otherwise.

lemma OMA.carry_term (q n : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) ≤ if q ≤ 2 * (n % q) then 1 else 0 := by
  have hdm := Nat.div_add_mod n q
  have hr := Nat.mod_lt n hq
  have h1 : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by linarith
  have h2 : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [h1, Nat.mul_add_div hq]
  generalize n % q = r at *
  generalize n / q = a at *
  split_ifs with h
  · have h3 : (2 * r) / q < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · have h3 : (2 * r) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  exact OMA.carry_term (p ^ j) n (pos_of_ne_zero (pow_ne_zero j hp.ne_zero))
