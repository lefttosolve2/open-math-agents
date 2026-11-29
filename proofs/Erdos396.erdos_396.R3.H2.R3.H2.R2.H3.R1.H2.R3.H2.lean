import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3.H2 := by
  intro p L n hp hn hdvd
  have hterm : ∀ j : ℕ, (2 * n) / p ^ j - 2 * (n / p ^ j) =
      if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j
    have hq : 0 < p ^ j := pow_pos hp.pos j
    have hmod : n % p ^ j < p ^ j := Nat.mod_lt _ hq
    have h1 : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
      have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
        have := Nat.mod_add_div n (p ^ j)
        calc 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) := by rw [this]
          _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
      rw [e, Nat.add_mul_div_left _ _ hq]
      ring
    rw [h1]
    split_ifs with hc
    · have : (2 * (n % p ^ j)) / p ^ j = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    · push_neg at hc
      have : (2 * (n % p ^ j)) / p ^ j = 0 := Nat.div_eq_of_lt hc
      omega
  simp only [hterm]
  rw [← Finset.card_filter]
  have hp1 : 1 < p := hp.one_lt
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) hdvd
    have hq : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdj
    have hjlt : j < p ^ j := Nat.lt_pow_self hp1
    obtain ⟨c, hc⟩ := hdj
    have hmod : n % p ^ j = p ^ j - 1 := by
      rcases c with _ | d
      · simp at hc
      · rw [mul_add, mul_one] at hc
        have e : n = (p ^ j - 1) + p ^ j * d := by omega
        rw [e, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    rw [hmod]
    omega
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := Finset.card_le_card hsub

