import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @theopavlove
-- H1 := ∀ p n j : ℕ, 0 < p →     (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  have hm : 0 < p ^ j := pow_pos hp j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt _ hm
  have hdm : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have hsplit : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdm]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hm, Nat.add_sub_cancel]
  by_cases hle : p ^ j ≤ 2 * (n % p ^ j)
  · rw [if_pos hle]
    have hlo : 1 * p ^ j ≤ 2 * (n % p ^ j) := by omega
    have hhi : 2 * (n % p ^ j) < 2 * p ^ j := by omega
    rw [Nat.div_eq_of_lt_le hlo hhi]
  · rw [if_neg hle]
    have hlt : 2 * (n % p ^ j) < p ^ j := by omega
    rw [Nat.div_eq_of_lt hlt]
