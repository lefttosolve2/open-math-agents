import OMAStatements.S_arxiv_2203_05234

open Filter Finset
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha _ hb hL hA
  let A (N : ℕ) := ∑ k ∈ Icc 1 N, a k
  let B (N : ℕ) := ∑ k ∈ Icc 1 N, a k*b k
  simp_rw [← Finset.sum_mul]
  change Tendsto (fun N => B N / (A N * L)) atTop (𝓝 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hb _ (show 0 < ε*L/2 by positivity)
  let C : ℝ := ∑ k ∈ Icc 1 M, a k*|b k-L|
  have hC : 0 ≤ C := sum_nonneg fun k hk => mul_nonneg (ha k (mem_Icc.mp hk).1) (abs_nonneg _)
  have eA := (tendsto_atTop.mp hA) (max 1 (2*C/(ε*L)+1))
  filter_upwards [eA] with N hN
  change max 1 (2*C/(ε*L)+1) ≤ A N at hN
  have hAN : 0 < A N := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hCN : C < (ε*L/2)*A N := by
    have h := (le_max_right (1 : ℝ) _).trans hN
    have h' : 2*C/(ε*L) < A N := by linarith
    have := (div_lt_iff₀ (mul_pos hε hL)).mp h'
    linarith
  have he : B N - A N*L = ∑ k ∈ Icc 1 N, a k*(b k-L) := by
    simp [A,B, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
  have hbnd : |B N-A N*L| ≤ (ε*L/2)*A N + C := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ ∑ k ∈ Icc 1 N, ((ε*L/2)*a k + (if k < M then a k*|b k-L| else 0)) := by
        apply sum_le_sum
        intro k hk
        have hk' := ha k (mem_Icc.mp hk).1
        rw [abs_of_nonneg hk']
        split_ifs with hkm
        · exact le_add_of_nonneg_left (mul_nonneg (by positivity) hk')
        · have hh := (hM k (le_of_not_gt hkm)).le
          rw [Real.dist_eq] at hh
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hh hk'
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter]
        apply add_le_add_right
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          have hm := mem_filter.mp hk
          exact mem_Icc.mpr ⟨(mem_Icc.mp hm.1).1, hm.2.le⟩
        · intro k hk _
          exact mul_nonneg (ha k (mem_Icc.mp hk).1) (abs_nonneg _)
  have hAL : 0 < A N*L := mul_pos hAN hL
  rw [Real.dist_eq, div_sub_one hAL.ne', abs_div, abs_of_pos hAL, div_lt_iff₀ hAL]
  linarith [hbnd,hCN]
