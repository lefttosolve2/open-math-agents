import OMAStatements.S_arxiv_2608_18402

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P _ β c r hsym hmass
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (2 : ℝ) • β - x
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall c r
  let B' : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall ((2 : ℝ) • β - c) r
  have hf_meas : Measurable f := (continuous_const.sub continuous_id).measurable
  have hpre : f ⁻¹' B = B' := by
    ext x
    simp only [Set.mem_preimage, B, B', f, Metric.mem_closedBall, dist_eq_norm]
    have hsub : (2 : ℝ) • β - x - c = -(x - ((2 : ℝ) • β - c)) := by abel
    rw [hsub, norm_neg]
  have hPB' : P B' = P B := by
    rw [← hpre, ← Measure.map_apply hf_meas Metric.isClosed_closedBall.measurableSet, hsym]
  have hinter : (B ∩ B').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint B B' := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : P (B ∪ B') = P B + P B' :=
      measure_union hdisj Metric.isClosed_closedBall.measurableSet
    have hle : P (B ∪ B') ≤ 1 := by
      calc
        P (B ∪ B') ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hgt : (1 : ENNReal) < P B + P B' := by
      rw [hPB', ← ENNReal.add_halves (1 : ENNReal)]
      exact ENNReal.add_lt_add hmass hmass
    rw [← hunion] at hgt
    exact not_lt_of_ge hle hgt
  rcases hinter with ⟨x, hxB, hxB'⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hxB hxB'
  have hsum : (2 : ℝ) • (c - β) = (c - x) + (x - ((2 : ℝ) • β - c)) := by
    rw [two_smul, two_smul]
    abel
  have hnorm : 2 * ‖c - β‖ ≤ 2 * r := by
    calc
      2 * ‖c - β‖ = ‖(2 : ℝ) • (c - β)‖ := by
        rw [norm_smul, Real.norm_ofNat]
      _ = ‖(c - x) + (x - ((2 : ℝ) • β - c))‖ := by rw [hsum]
      _ ≤ ‖c - x‖ + ‖x - ((2 : ℝ) • β - c)‖ := norm_add_le _ _
      _ = ‖x - c‖ + ‖x - ((2 : ℝ) • β - c)‖ := by rw [norm_sub_rev]
      _ ≤ r + r := add_le_add hxB hxB'
      _ = 2 * r := by ring
  linarith
