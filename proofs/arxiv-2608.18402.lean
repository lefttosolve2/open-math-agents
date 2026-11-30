import OMAStatements.S_arxiv_2608_18402
import Mathlib

open OMA.S_arxiv_2608_18402 MeasureTheory

namespace OMA.P_arxiv_2608_18402
end OMA.P_arxiv_2608_18402

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hball
  by_contra hlt
  push Not at hlt
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (2 : ℝ) • β - x with hf
  have hfm : Measurable f := by fun_prop
  have hpre : f ⁻¹' Metric.closedBall c r = Metric.closedBall ((2 : ℝ) • β - c) r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hf]
    rw [← norm_neg, show -((2 : ℝ) • β - x - c) = x - ((2 : ℝ) • β - c) by abel]
  have hT : P (Metric.closedBall ((2 : ℝ) • β - c) r) = P (Metric.closedBall c r) := by
    rw [← hpre, ← Measure.map_apply hfm Metric.isClosed_closedBall.measurableSet, hsym]
  have hdisj : Disjoint (Metric.closedBall c r) (Metric.closedBall ((2 : ℝ) • β - c) r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    have h1 : ‖c - ((2 : ℝ) • β - c)‖ ≤ r + r := by
      calc ‖c - ((2 : ℝ) • β - c)‖ = ‖(x - ((2 : ℝ) • β - c)) - (x - c)‖ := by congr 1; abel
        _ ≤ ‖x - ((2 : ℝ) • β - c)‖ + ‖x - c‖ := norm_sub_le _ _
        _ ≤ r + r := by linarith
    have h2 : c - ((2 : ℝ) • β - c) = (2 : ℝ) • (c - β) := by
      rw [smul_sub, two_smul, two_smul]; abel
    rw [h2, norm_smul] at h1
    norm_num at h1
    linarith
  have hunion := measure_union hdisj Metric.isClosed_closedBall.measurableSet (μ := P)
  rw [hT] at hunion
  have hle : P (Metric.closedBall c r ∪ Metric.closedBall ((2 : ℝ) • β - c) r) ≤ 1 := prob_le_one
  rw [hunion] at hle
  have : (1 : ENNReal) < P (Metric.closedBall c r) + P (Metric.closedBall c r) := by
    calc (1 : ENNReal) = 1 / 2 + 1 / 2 := by rw [ENNReal.add_halves]
      _ < P (Metric.closedBall c r) + P (Metric.closedBall c r) := ENNReal.add_lt_add hball hball
  exact absurd hle (not_le.mpr this)
