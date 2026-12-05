import OMAStatements.S_arxiv_2203_05234

open OMA.S_arxiv_2203_05234 Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha _ hb hL hS
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεL : 0 < ε * L / 2 := by positivity
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 hb (ε * L / 2) hεL
  set M : ℕ := max M0 1
  set C : ℝ := ∑ k ∈ Finset.Icc 1 M, a k * |b k - L|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun k hk =>
      mul_nonneg (ha k (Finset.mem_Icc.1 hk).1) (abs_nonneg _)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hS (max 1 (2 * (C + 1) / (ε * L))))
  refine ⟨max M N1, fun N hN => ?_⟩
  have hMN : M ≤ N := le_trans (le_max_left M N1) hN
  have hN1N : N1 ≤ N := le_trans (le_max_right M N1) hN
  set S : ℝ := ∑ k ∈ Finset.Icc 1 N, a k
  have hS_ge : max 1 (2 * (C + 1) / (ε * L)) ≤ S := hN1 N hN1N
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hS_ge)
  have hS_big : 2 * (C + 1) / (ε * L) ≤ S := le_trans (le_max_right _ _) hS_ge
  have hSL_pos : 0 < S * L := mul_pos hS_pos hL
  have hden : ∑ k ∈ Finset.Icc 1 N, a k * L = S * L := (Finset.sum_mul _ _ _).symm
  have hdiff : (∑ k ∈ Finset.Icc 1 N, a k * b k) / (∑ k ∈ Finset.Icc 1 N, a k * L) - 1 =
      (∑ k ∈ Finset.Icc 1 N, a k * (b k - L)) / (S * L) := by
    rw [hden, div_sub_one (ne_of_gt hSL_pos), ← hden, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hSL_pos, div_lt_iff₀ hSL_pos]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_split : ∑ k ∈ Finset.Icc 1 N, a k * (b k - L) =
      (∑ k ∈ Finset.Icc 1 M, a k * (b k - L)) +
      (∑ k ∈ Finset.Icc (M + 1) N, a k * (b k - L)) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hhead : |∑ k ∈ Finset.Icc 1 M, a k * (b k - L)| ≤ C := by
    calc |∑ k ∈ Finset.Icc 1 M, a k * (b k - L)|
        ≤ ∑ k ∈ Finset.Icc 1 M, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ = C := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (ha k (Finset.mem_Icc.1 hk).1)]
  have htail : |∑ k ∈ Finset.Icc (M + 1) N, a k * (b k - L)| ≤ S * (ε * L / 2) := by
    have h1 : |∑ k ∈ Finset.Icc (M + 1) N, a k * (b k - L)| ≤
        ∑ k ∈ Finset.Icc (M + 1) N, a k * (ε * L / 2) := by
      calc |∑ k ∈ Finset.Icc (M + 1) N, a k * (b k - L)|
          ≤ ∑ k ∈ Finset.Icc (M + 1) N, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc (M + 1) N, a k * (ε * L / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_mem := Finset.mem_Icc.1 hk
            have ha_k : 0 ≤ a k := ha k (by omega)
            have hkM0 : M0 ≤ k := le_trans (le_max_left M0 1) (by omega)
            have hbk : |b k - L| ≤ ε * L / 2 := le_of_lt (by simpa [Real.dist_eq] using hM0 k hkM0)
            rw [abs_mul, abs_of_nonneg ha_k]
            exact mul_le_mul_of_nonneg_left hbk ha_k
    have h2 : ∑ k ∈ Finset.Icc (M + 1) N, a k ≤ S := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => ha k (Finset.mem_Icc.1 hk).1
      intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    calc |∑ k ∈ Finset.Icc (M + 1) N, a k * (b k - L)|
        ≤ ∑ k ∈ Finset.Icc (M + 1) N, a k * (ε * L / 2) := h1
      _ = (∑ k ∈ Finset.Icc (M + 1) N, a k) * (ε * L / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (ε * L / 2) := mul_le_mul_of_nonneg_right h2 (le_of_lt hεL)
  have hC1 : C + 1 ≤ S * (ε * L / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hS_big (le_of_lt (mul_pos hε hL))
    rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hε hL))] at hmul
    linarith
  have htri : |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)| ≤ C + S * (ε * L / 2) := by
    rw [hsum_split]
    exact (abs_add_le _ _).trans (add_le_add hhead htail)
  linarith
