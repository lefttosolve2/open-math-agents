import OMAReductions.R_Erdos1184_erdos_1184_R1

-- Credit: @Oceanswave
/-! Sequence-specialization and rational-precision `Tendsto` bridge
(`Erdos1184.erdos_1184.R1.H1`). -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1.H1 := by
  intro h2 ρ hρ α hα n hn_tend
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m : ℕ := max 1 (⌈2 / ε⌉₊ + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_lt : 1 / (m : ℝ) < ε := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2_nat : ⌈2 / ε⌉₊ + 1 ≤ m := le_max_right 1 _
    have h2' : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2_nat
    have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
    have h3 : 1 / ε < (m : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at h3
    rw [div_lt_iff₀ hm_pos]
    linarith
  obtain ⟨d, K, hd1, hK⟩ := h2 ρ hρ α hα m hm1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hn_tend (1 / (d : ℝ)) (by positivity)
  refine ⟨max K K1, fun k hk => ?_⟩
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hkK1 : K1 ≤ k := (le_max_right _ _).trans hk
  have hlog_close : |Real.log (n k : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) := by
    simpa [Real.dist_eq] using hK1 k hkK1
  have hbound := hK k hkK (n k) hlog_close
  rw [Real.dist_eq]
  exact hbound.trans_lt hm_lt
