import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

open Filter

private lemma prod_Icc_triple (n : ℕ) :
    ∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2) := by
  have hset : Finset.Icc n (n + 2) = {n, n + 1, n + 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  ring

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set k1 := max k 1
  have hk1 : 1 ≤ k1 := le_max_right k 1
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast (by omega : 0 < k1)
  have hinv_lt : (1 : ℝ) / (k1 : ℝ) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have hgt : 1 / ε < (k1 : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
    have h1 := (div_lt_iff₀ hε).mp hgt
    linarith
  obtain ⟨N, hN⟩ := h k1 hk1
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn3_pos.le), prod_Icc_triple]
  have hle : (k1 : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast hN n hnN
  have hdiv : (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (k1 : ℝ) := by
    rw [div_le_div_iff₀ hn3_pos hk1_pos]
    linarith
  exact lt_of_le_of_lt hdiv hinv_lt
