import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

/-!
Bridge for Erdős 390, step R1.H2.R1.H1: the cleared-denominator Cauchy criterion implies that
`(f n - 2n) / (n / log n)` converges. Dividing the hypothesis by `j * k > 0` shows that
`g n = (f n - 2n) * log n / n` is a Cauchy sequence; since `ℝ` is complete it has a limit,
and `g n` equals the target expression for every `n`.
-/

namespace OMAErdos390Bridge

open Filter Topology

theorem key_bound (m : ℕ) (hm : 1 ≤ m) (j k : ℝ) (hj : 0 < j) (hk : 0 < k) (a b : ℝ)
    (h : (m : ℝ) * |a * k - b * j| ≤ j * k) : |a / j - b / k| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : a / j - b / k = (a * k - b * j) / (j * k) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hj hk), div_le_div_iff₀ (mul_pos hj hk) hm']
  linarith

end OMAErdos390Bridge

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro h
  set g : ℕ → ℝ := fun n => ((Erdos390.f n : ℝ) - 2 * (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ)
    with hg
  have hc : CauchySeq g := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    obtain ⟨N, hN2, hN⟩ := h m hm1
    refine ⟨N, fun n hn => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb := OMAErdos390Bridge.key_bound m hm1 N n hNpos hnpos _ _ (hN N n le_rfl hn)
    rw [Real.dist_eq, abs_sub_comm]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmpos]
      rw [div_lt_iff₀ hε] at hm
      linarith
    exact lt_of_le_of_lt hb this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, ?_⟩
  convert hL using 1
  funext n
  simp only [hg]
  rw [div_div_eq_mul_div]
