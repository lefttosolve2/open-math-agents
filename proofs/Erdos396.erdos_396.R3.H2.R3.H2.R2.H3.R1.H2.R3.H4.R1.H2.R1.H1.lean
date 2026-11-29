import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R1.H2.R1
-- Credit: @josusanmartin
-- Kummer counts carries of X + X in base p up to the cutoff 2 * X + 1, and each carry makes the floor difference at least 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e : X + X = 2 * X := by ring
  have key := padicValNat_choose' (p := p) (n := X) (k := X) (b := 2 * X + 1)
    (by rw [e]; exact Nat.lt_succ_of_le (Nat.log_le_self p (2 * X)))
  rw [e] at key
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, key]
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod X (p ^ j)
  split_ifs with h
  · have h1 : (2 * (X / p ^ j) + 1) * p ^ j ≤ 2 * X := by nlinarith [hdm, h]
    have h2 : 2 * (X / p ^ j) + 1 ≤ 2 * X / p ^ j := (Nat.le_div_iff_mul_le hq).mpr h1
    omega
  · exact Nat.zero_le _
