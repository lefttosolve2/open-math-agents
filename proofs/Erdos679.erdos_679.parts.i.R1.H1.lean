import OMAReductions.R_Erdos679_erdos_679_parts_i_R1

/- Pick m with 1/m < ε and use H2's K ≥ 3. For k > K we have log log k > 0, so ω(n - k) · log log k < (1 + 1/m) log k ≤ (1 + ε) log k; divide by log log k. H2's n ≥ N for every N gives the frequently. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1.H1 := by
  intro hH ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hme : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast hm1)]
    rw [div_lt_iff₀ hε] at hm; linarith
  obtain ⟨K, hK3, hK⟩ := hH m hm1
  refine ⟨K, Filter.frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hnN, hn⟩ := hK N
  refine ⟨n, hnN, fun k hk hkn => ?_⟩
  have h := hn k hk hkn
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
  have hL : 1 < Real.log k := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hLL : 0 < Real.log (Real.log k) := Real.log_pos hL
  have hω : (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) = ((n - k).primeFactors.card : ℝ) := by
    congr 1
  rw [hω, lt_div_iff₀ hLL]
  have : (1 + 1 / (m : ℝ)) * Real.log k ≤ (1 + ε) * Real.log k := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith
