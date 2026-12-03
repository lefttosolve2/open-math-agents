import OMAStatements.S_arxiv_2608_18402
import Mathlib

/-!
The reflected ball has the same mass as the ball, so both have mass more than one half and
they cannot be disjoint. A common point x gives norm (2 (c - beta)) at most
norm (2 beta - x - c) + norm (x - c), which is at most 2 r.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P _ β c r hsym hP
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) :=
    measurable_const.sub measurable_id
  have h1 : P ((fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) ⁻¹' Metric.closedBall c r)
      = P (Metric.closedBall c r) := by
    have h0 := MeasureTheory.Measure.map_apply (μ := P) hg
      (measurableSet_closedBall (x := c) (ε := r))
    rw [hsym] at h0
    exact h0.symm
  by_contra hcon
  have hdisj : Disjoint
      ((fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) ⁻¹' Metric.closedBall c r)
      (Metric.closedBall c r) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hcon
    have hx1' : dist ((2 : ℝ) • β - x) c ≤ r :=
      Metric.mem_closedBall.mp (Set.mem_preimage.mp hx1)
    have hx2' : dist x c ≤ r := Metric.mem_closedBall.mp hx2
    rw [dist_eq_norm] at hx1' hx2'
    have h3 : (2 : ℝ) • (c - β) = -((2 : ℝ) • β - x - c) - (x - c) := by
      rw [smul_sub, two_smul, two_smul]
      abel
    have h4 : ‖(2 : ℝ) • (c - β)‖ = 2 * ‖c - β‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_two]
    have h5 : ‖(2 : ℝ) • (c - β)‖ ≤ ‖(2 : ℝ) • β - x - c‖ + ‖x - c‖ := by
      rw [h3]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    linarith
  have h6 := MeasureTheory.measure_union (μ := P) hdisj
    (measurableSet_closedBall (x := c) (ε := r))
  rw [h1] at h6
  have h7 : P ((fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) ⁻¹' Metric.closedBall c r
      ∪ Metric.closedBall c r) ≤ 1 := MeasureTheory.prob_le_one
  rw [h6] at h7
  have h8 := ENNReal.add_lt_add hP hP
  rw [ENNReal.add_halves] at h8
  exact absurd h8 (not_lt.mpr h7)
