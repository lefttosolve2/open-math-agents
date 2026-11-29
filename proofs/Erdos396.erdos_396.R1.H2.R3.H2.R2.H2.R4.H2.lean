import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →     L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4.H2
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
