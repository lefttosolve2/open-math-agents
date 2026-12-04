import OMAStatements.S_mo_371425

namespace OMA.P_mo_371425
open OMA.S_mo_371425

theorem solution : ∀ p r : ℝ, 0 < r → Metric.diam (Metric.ball p r) / r = 2 := by
  intro p r hr
  have hdiam : Metric.diam (Metric.ball p r) = 2 * r := by
    apply le_antisymm
    · exact Metric.diam_ball (le_of_lt hr)
    · by_contra hlt
      have hgt : Metric.diam (Metric.ball p r) < 2 * r := not_le.mp hlt
      set ε : ℝ := min (r / 2) ((2 * r - Metric.diam (Metric.ball p r)) / 4)
      have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
      have hεr : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hεd : 2 * ε < 2 * r - Metric.diam (Metric.ball p r) := by
        have h1 : ε ≤ (2 * r - Metric.diam (Metric.ball p r)) / 4 := min_le_right _ _
        linarith
      have hx : p - (r - ε) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : p - (r - ε) - p = -(r - ε) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hy : p + (r - ε) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : p + (r - ε) - p = r - ε := by ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hd : dist (p - (r - ε)) (p + (r - ε)) ≤ Metric.diam (Metric.ball p r) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_ball hx hy
      rw [Real.dist_eq] at hd
      have hsub : p - (r - ε) - (p + (r - ε)) = -(2 * (r - ε)) := by ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)] at hd
      linarith
  rw [hdiam]
  field_simp [ne_of_gt hr]

end OMA.P_mo_371425

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := OMA.P_mo_371425.solution
