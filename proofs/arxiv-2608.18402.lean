import OMAStatements.S_arxiv_2608_18402

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hball
  by_contra hlt
  push Not at hlt
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) :=
    (continuous_const.sub continuous_id).measurable
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) ⁻¹' closedBall c r =
      closedBall ((2 : ℝ) • β - c) r := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall, dist_eq_norm]
    rw [show (2 : ℝ) • β - x - c = -(x - ((2 : ℝ) • β - c)) by abel, norm_neg]
  have hm2 : P (closedBall ((2 : ℝ) • β - c) r) = P (closedBall c r) := by
    rw [← hpre, ← Measure.map_apply hf measurableSet_closedBall, hsym]
  have hdisj : Disjoint (closedBall c r) (closedBall ((2 : ℝ) • β - c) r) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_closedBall, dist_eq_norm] at hx1 hx2
    have h : (2 : ℝ) • (c - β) = (x - ((2 : ℝ) • β - c)) - (x - c) := by
      rw [two_smul, two_smul]; abel
    have h2 : ‖(2 : ℝ) • (c - β)‖ ≤ r + r := by
      rw [h]; exact (norm_sub_le _ _).trans (add_le_add hx2 hx1)
    rw [norm_smul] at h2
    norm_num at h2
    linarith
  have hu := measure_union (μ := P) hdisj (measurableSet_closedBall (x := (2 : ℝ) • β - c) (ε := r))
  rw [hm2] at hu
  have hle : P (closedBall c r ∪ closedBall ((2 : ℝ) • β - c) r) ≤ 1 := prob_le_one
  rw [hu] at hle
  have hlt2 : (1 : ENNReal) / 2 + 1 / 2 < P (closedBall c r) + P (closedBall c r) :=
    ENNReal.add_lt_add hball hball
  rw [ENNReal.add_halves] at hlt2
  exact absurd (lt_of_lt_of_le hlt2 hle) (lt_irrefl 1)
