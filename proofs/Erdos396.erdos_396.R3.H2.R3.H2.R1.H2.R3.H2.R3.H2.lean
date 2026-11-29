import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H2
  have g41 : ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → L ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    intro p n L hp hn hd
    have key : ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hd
      have hq : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hmod : n % p ^ j = p ^ j - 1 := by
        obtain ⟨k, hk⟩ := hdj
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hk
          · omega
        have : n = (p ^ j - 1) + p ^ j * (k - 1) := by
          have : p ^ j * k = p ^ j * (k - 1) + p ^ j := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    calc L = (Finset.Icc 1 L).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro j hj
        have hk := key j hj
        rw [Finset.mem_Icc] at hj
        have hm := Nat.mod_le n (p ^ j)
        have : j < p ^ j := Nat.lt_pow_self hp.one_lt
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj.1, by omega⟩, hk⟩
  intro p a n hp hd
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    have := Nat.le_of_dvd one_pos hd
    have : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have := hp.two_le
    simp at *; omega
  have hf := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1) hp
    (by have := Nat.log_lt_self p (show n + n ≠ 0 by omega); omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
  have := g41 p n a hp hn hd
  convert this using 3
  exact ⟨fun h => by omega, fun h => by omega⟩
