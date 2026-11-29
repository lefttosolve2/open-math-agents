import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3

/- If `p ^ L ∣ n + 1` then for every `1 ≤ j ≤ L` we have `n % p ^ j = p ^ j - 1`,
which is a carry digit; and `L < p ^ L ≤ n + 1`, so all such `j` lie in the range. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H2 := by
  intro p n L hp hn hdvd
  have hp2 := hp.two_le
  have hL : L < 2 * n + 1 := by
    have h1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : L < p ^ L := Nat.lt_pow_self hp.one_lt
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hq : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
      have hq2 : p ≤ p ^ j := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj.1
      have hmod : n % p ^ j < p ^ j := Nat.mod_lt _ (by omega)
      have hdm : n + 1 = p ^ j * (n / p ^ j) + (n % p ^ j + 1) := by
        rw [← add_assoc, Nat.div_add_mod]
      have h3 : p ^ j ∣ n % p ^ j + 1 := by
        rw [hdm] at hq
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hq
      have h4 := Nat.le_of_dvd (Nat.succ_pos _) h3
      generalize n % p ^ j = r at *
      generalize p ^ j = q at *
      omega
