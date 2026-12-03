import OMAStatements.S_mo_371425

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  have hdiam : Metric.diam (Metric.ball p r) = 2 * r := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      rw [Metric.mem_ball] at hx hy
      calc
        dist x y ≤ dist x p + dist p y := dist_triangle x p y
        _ = dist x p + dist y p := by rw [dist_comm p y]
        _ ≤ r + r := add_le_add hx.le hy.le
        _ = 2 * r := by ring
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ := min (r / 2) (ε / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδε : 2 * δ ≤ ε := by
        have := min_le_right (r / 2) (ε / 2)
        linarith
      have hx : p - (r - δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : p - (r - δ) - p = -(r - δ) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hy : p + (r - δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : p + (r - δ) - p = r - δ := by ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hdist : dist (p - (r - δ)) (p + (r - δ)) ≤ Metric.diam (Metric.ball p r) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_ball hx hy
      rw [Real.dist_eq] at hdist
      have hsub : p - (r - δ) - (p + (r - δ)) = -(2 * (r - δ)) := by ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)] at hdist
      linarith
  rw [hdiam]
  field_simp [hr.ne']
