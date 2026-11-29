import OMAStatements.S_mo_250339

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := by omega
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * a ≤ b ^ k := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (2 * a)
    exact h.exists
  refine Summable.of_norm_bounded_eventually_nat (g := fun i : ℕ => (1 / 2 : ℝ) ^ i)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max k 4, fun i hi => ?_⟩
  have hk_le : k ≤ i := le_trans (le_max_left _ _) hi
  have h4_le : 4 ≤ i := le_trans (le_max_right _ _) hi
  have hki : k * i ≤ 2 ^ i := (Nat.mul_le_mul_right i hk_le).trans (sq_le_two_pow i h4_le)
  have hb0 : (0 : ℝ) < b := by linarith
  have hnonneg : 0 ≤ a ^ i * (1 / b) ^ (2 ^ i) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, one_div, inv_pow]
  have hpow : (2 * a) ^ i ≤ b ^ (2 ^ i) := calc
    (2 * a) ^ i ≤ (b ^ k) ^ i := pow_le_pow_left₀ (by positivity) hk i
    _ = b ^ (k * i) := by rw [← pow_mul]
    _ ≤ b ^ (2 ^ i) := pow_le_pow_right₀ hb.le hki
  have hpos : (0 : ℝ) < b ^ (2 ^ i) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_div, inv_pow, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ i)]
  have hmul : a ^ i * 2 ^ i = (2 * a) ^ i := by rw [mul_comm, mul_pow]
  linarith
