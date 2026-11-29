import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3
-- Credit: @Lexovian

private lemma carry_le_ite (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) ≤ if d ≤ 2 * (n % d) then 1 else 0 := by
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    calc 2 * n = 2 * (d * (n / d) + n % d) := by rw [hdiv]
      _ = d * (2 * (n / d)) + 2 * (n % d) := by ring
  split_ifs with h
  · have hle : (2 * n) / d < 2 * (n / d) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
    omega
  · have hlt : 2 * (n % d) < d := by omega
    have heq : (2 * n) / d = 2 * (n / d) := by
      rw [h2n, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  exact carry_le_ite n (p ^ j) (pow_pos hp.pos j)
