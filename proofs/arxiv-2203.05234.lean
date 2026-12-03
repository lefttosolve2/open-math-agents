import OMAStatements.S_arxiv_2203_05234

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hS
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hbL (ε * L / 2) (by positivity)
  set C := ∑ k ∈ Finset.Icc 1 K, a k * |b k - L| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun k hk =>
    mul_nonneg (ha k (Finset.mem_Icc.1 hk).1) (abs_nonneg _))
  set M := 2 * C / (ε * L) + 1 with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hS M)
  refine ⟨max N1 K, fun N hN => ?_⟩
  set SN := ∑ k ∈ Finset.Icc 1 N, a k with hSN
  have hSM : M ≤ SN := hN1 N (le_of_max_le_left hN)
  have hSpos : 0 < SN := lt_of_lt_of_le hMpos hSM
  have hnum : (∑ k ∈ Finset.Icc 1 N, a k * b k) - ∑ k ∈ Finset.Icc 1 N, a k * L =
      ∑ k ∈ Finset.Icc 1 N, a k * (b k - L) := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext k; ring
  have hden : ∑ k ∈ Finset.Icc 1 N, a k * L = L * SN := by
    rw [hSN, Finset.mul_sum]; congr 1; funext k; ring
  have hbound : |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)| ≤ C + ε * L / 2 * SN := by
    calc |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)|
        ≤ ∑ k ∈ Finset.Icc 1 N, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((if k ≤ K then a k * |b k - L| else 0) + a k * (ε * L / 2)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 := (Finset.mem_Icc.1 hk).1
          rw [abs_mul, abs_of_nonneg (ha k hk1)]
          have hak := ha k hk1
          split_ifs with hkK
          · nlinarith [mul_nonneg hak (by positivity : (0:ℝ) ≤ ε * L / 2)]
          · have : |b k - L| < ε * L / 2 := by
              have := hK k (by omega)
              rwa [Real.dist_eq] at this
            nlinarith [mul_le_mul_of_nonneg_left this.le hak]
      _ = (∑ k ∈ Finset.Icc 1 N, (if k ≤ K then a k * |b k - L| else 0)) + ε * L / 2 * SN := by
          rw [Finset.sum_add_distrib, hSN, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun k _ => ?_); ring
      _ ≤ C + ε * L / 2 * SN := by
          gcongr
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            omega
          · intro k hk _
            exact mul_nonneg (ha k (Finset.mem_Icc.1 hk).1) (abs_nonneg _)
  rw [Real.dist_eq, div_sub_one (by rw [hden]; positivity), hnum, hden, abs_div,
    abs_of_pos (by positivity : 0 < L * SN), div_lt_iff₀ (by positivity)]
  have h2 : 2 * C < ε * L * SN := by
    have : 2 * C / (ε * L) < SN := by linarith
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  nlinarith
