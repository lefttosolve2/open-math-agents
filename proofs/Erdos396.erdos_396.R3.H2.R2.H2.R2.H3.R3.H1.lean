import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H1
  have g20 : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) → p ∣ Nat.centralBinom n := by
    intro p n hp ⟨j, hj1, hj⟩
    have hmod := Nat.mod_le n (p ^ j)
    have hlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have hf := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne', hf]
    apply Finset.one_le_card.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩⟩
  intro n p j hp hj h
  apply g20 p n hp ⟨j, hj, ?_⟩
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have h1 := Nat.div_add_mod n (p ^ j)
  by_contra hc
  have hc' : 2 * (n % p ^ j) < p ^ j := by omega
  have : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega
