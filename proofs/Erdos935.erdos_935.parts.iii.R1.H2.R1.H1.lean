import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

-- Credit: @deepqntm

/-! The integer estimate with a multiplier larger than the reciprocal tolerance
bounds the nonnegative ratio strictly below that tolerance. -/

open Filter Finset

private lemma tripleProduct (n : ℕ) :
    (∏ x ∈ Icc n (n + 2), x) = n * (n + 1) * (n + 2) := by
  have hs : Icc n (n + 2) = {n, n + 1, n + 2} := by
    ext j
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hs]
  simp [mul_assoc]

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := (one_div_pos.mpr hε).trans hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  obtain ⟨N, hN⟩ := h k hkNat
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have bound : (k : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), tripleProduct]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hkpos).mpr (by linarith [(div_lt_iff₀ hε).mp hk]) :
    1 / (k : ℝ) < ε)
  exact (div_le_div_iff₀ (pow_pos hnpos 3) hkpos).mpr (by simpa [mul_comm] using bound)
