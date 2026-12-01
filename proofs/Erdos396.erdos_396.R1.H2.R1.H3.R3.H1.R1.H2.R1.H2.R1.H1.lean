import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1
-- Credit: @LK46DPA
-- H1 := ∀ p n j : ℕ, 0 < p →     (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  set q := p ^ j
  have hq : 0 < q := pow_pos hp j
  set a := n / q
  set r := n % q
  have hdiv : q * a + r = n := Nat.div_add_mod n q
  have hn : 2 * n = 2 * r + q * (2 * a) := by
    calc 2 * n = 2 * (q * a + r) := by rw [hdiv]
      _ = 2 * r + q * (2 * a) := by ring
  have hr : r < q := Nat.mod_lt n hq
  rw [hn, Nat.add_mul_div_left _ _ hq]
  split_ifs with h
  · have hdiv : (2 * r) / q = 1 := by
      rw [Nat.div_eq_of_lt_le] <;> omega
    omega
  · have hdiv : (2 * r) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega

