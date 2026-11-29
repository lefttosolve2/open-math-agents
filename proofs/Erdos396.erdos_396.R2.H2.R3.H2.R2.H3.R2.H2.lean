import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H2
  have g20 : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) → p ∣ Nat.centralBinom n := by
    intro p n hp ⟨j, hj1, hj⟩
    have hmod := Nat.mod_le n (p ^ j)
    have hlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have hf := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne', hf]
    apply Finset.one_le_card.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩⟩
  intro n p r hp h
  apply g20 p n hp ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le (n % p ^ r)]
