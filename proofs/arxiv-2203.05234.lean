import OMAStatements.S_arxiv_2203_05234

namespace OMA.P_arxiv_2203_05234

open OMA.S_arxiv_2203_05234 Filter Topology

theorem solution : ∀ (a b : ℕ → ℝ) (L : ℝ), (∀ k, 1 ≤ k → 0 ≤ a k) → (∀ k, 1 ≤ k → 0 ≤ b k) →
    Tendsto b atTop (𝓝 L) → 0 < L →
    Tendsto (fun N => ∑ k ∈ Finset.Icc 1 N, a k) atTop atTop →
    Tendsto (fun N => (∑ k ∈ Finset.Icc 1 N, a k * b k) / (∑ k ∈ Finset.Icc 1 N, a k * L))
      atTop (𝓝 1) := by
  intro a b L ha hb htb hL hsum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htb (ε * L / 2) (by positivity)
  set C : ℝ := ∑ k ∈ Finset.Icc 1 K, a k * |b k - L|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun k hk => mul_nonneg (ha k (Finset.mem_Icc.mp hk).1) (abs_nonneg _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hsum (max 1 (2 * C / (ε * L) + 1)))
  refine ⟨max K N₀, fun N hN => ?_⟩
  have hNK : K ≤ N := le_trans (le_max_left K N₀) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right K N₀) hN
  set S : ℝ := ∑ k ∈ Finset.Icc 1 N, a k
  have hS_ge : max 1 (2 * C / (ε * L) + 1) ≤ S := hN₀ N hNN₀
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hS_ge)
  have hden : ∑ k ∈ Finset.Icc 1 N, a k * L = S * L := by
    rw [← Finset.sum_mul]
  rw [Real.dist_eq, hden]
  have hSL_pos : 0 < S * L := mul_pos hS_pos hL
  have hdiff : (∑ k ∈ Finset.Icc 1 N, a k * b k) / (S * L) - 1 =
      (∑ k ∈ Finset.Icc 1 N, a k * (b k - L)) / (S * L) := by
    rw [div_sub_one hSL_pos.ne']
    congr 1
    rw [← hden, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff, abs_div, abs_of_pos hSL_pos, div_lt_iff₀ hSL_pos]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have habs_le : |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)| ≤
      ∑ k ∈ Finset.Icc 1 N, a k * |b k - L| := by
    calc |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)|
        ≤ ∑ k ∈ Finset.Icc 1 N, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc 1 N, a k * |b k - L| := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (ha k (Finset.mem_Icc.mp hk).1)]
  conv_rhs at habs_le => rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Icc (K + 1) N, a k * |b k - L| ≤
      (ε * L / 2) * S := by
    have h1 : ∑ k ∈ Finset.Icc (K + 1) N, a k * |b k - L| ≤
        ∑ k ∈ Finset.Icc (K + 1) N, a k * (ε * L / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hbk : |b k - L| < ε * L / 2 := by
        simpa [Real.dist_eq] using hK k (by omega)
      exact mul_le_mul_of_nonneg_left hbk.le (ha k (by omega))
    have h2 : ∑ k ∈ Finset.Icc (K + 1) N, a k ≤ S := by
      change ∑ k ∈ Finset.Icc (K + 1) N, a k ≤ ∑ k ∈ Finset.Icc 1 N, a k
      rw [hsplit, Finset.sum_union hdisj]
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, a k :=
        Finset.sum_nonneg fun k hk => ha k (Finset.mem_Icc.mp hk).1
      linarith
    rw [← Finset.sum_mul] at h1
    calc ∑ k ∈ Finset.Icc (K + 1) N, a k * |b k - L|
        ≤ (∑ k ∈ Finset.Icc (K + 1) N, a k) * (ε * L / 2) := h1
      _ ≤ S * (ε * L / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (ε * L / 2) * S := mul_comm _ _
  have hC_lt : C < (ε * L / 2) * S := by
    have hS2 : 2 * C / (ε * L) + 1 ≤ S := le_trans (le_max_right _ _) hS_ge
    have hεL : 0 < ε * L := mul_pos hε hL
    have hmul := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ ε * L / 2)
    have hsimp : ε * L / 2 * (2 * C / (ε * L) + 1) = C + ε * L / 2 := by
      field_simp [hεL.ne']
    linarith
  dsimp only [C] at hC_lt
  have hhalf : ε * (S * L) = (ε * L / 2) * S + (ε * L / 2) * S := by ring
  exact lt_of_le_of_lt habs_le (by linarith)

end OMA.P_arxiv_2203_05234

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := OMA.P_arxiv_2203_05234.solution
