import OMAReductions.R_Erdos100_erdos_100_R1

-- Credit: @Oceanswave
/-! Finite-set diameter realization and integer-scale bridge (`Erdos100.erdos_100.R1.H1`). -/

open Set Metric Filter Real
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos100_erdos_100_R1.H1 := by
  rintro ⟨K, N, hK, hmain⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨(1 : ℝ) / (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro A hcard hsep
  obtain ⟨p, hp, q, hq, hlt⟩ := hmain n hn A hcard hsep
  have hle_diam : dist p q ≤ Metric.diam (A : Set ℝ²) :=
    Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded
      (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
  have hdiv : (1 : ℝ) / (K : ℝ) * (n : ℝ) < dist p q := by
    rw [one_div, inv_mul_lt_iff₀ hK_pos]
    exact hlt
  exact lt_of_lt_of_le hdiv hle_diam
