import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2_H4_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H4.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H4.R3
-- Credit: @josusanmartin
-- Each term (2 * X) / p ^ j - 2 * (X / p ^ j) is 0 or 1, and it is 1 only at a carry of X + X in base p, which Kummer's theorem counts.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2_H4_R3.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e : X + X = 2 * X := by ring
  have key := padicValNat_choose' (p := p) (n := X) (k := X) (b := Nat.log p (2 * X) + 1)
    (by rw [e]; exact Nat.lt_succ_self _)
  rw [e] at key
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, key]
  have hIco : Finset.Ico 1 (Nat.log p (2 * X) + 1) = Finset.Icc 1 (Nat.log p (2 * X)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco, Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod X (p ^ j)
  have hmod : X % p ^ j < p ^ j := Nat.mod_lt _ hq
  split_ifs with h
  · have h1 : 2 * X < (2 * (X / p ^ j) + 2) * p ^ j := by nlinarith [hdm, hmod]
    have h2 : 2 * X / p ^ j < 2 * (X / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hq).mpr h1
    omega
  · have h' : X % p ^ j + X % p ^ j < p ^ j := not_le.mp h
    have h1 : 2 * X < (2 * (X / p ^ j) + 1) * p ^ j := by nlinarith [hdm, h']
    have h2 : 2 * X / p ^ j < 2 * (X / p ^ j) + 1 := (Nat.div_lt_iff_lt_mul hq).mpr h1
    omega
