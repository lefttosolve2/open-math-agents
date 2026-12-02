import OMAStatements.S_arxiv_2608_18402
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hmass
  by_contra hlt
  push_neg at hlt
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall c r with hS
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => (2 : ℝ) • β - x with hf
  have hfm : Measurable f := by
    have : Continuous f := by fun_prop
    exact this.measurable
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hpre : P (f ⁻¹' S) = P S := by
    have := Measure.map_apply hfm hSm (μ := P)
    rw [hsym] at this
    exact this.symm
  have hdisj : Disjoint S (f ⁻¹' S) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [hS, hf, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx hx'
    have h4 : (x - c) + ((2 : ℝ) • β - x - c) = (2 : ℝ) • (β - c) := by
      rw [two_smul, two_smul]; abel
    have h5 : ‖(2 : ℝ) • (β - c)‖ ≤ ‖x - c‖ + ‖(2 : ℝ) • β - x - c‖ := by
      rw [← h4]; exact norm_add_le _ _
    have h6 : ‖(2 : ℝ) • (β - c)‖ = 2 * ‖c - β‖ := by
      rw [norm_smul, norm_sub_rev]; simp
    linarith
  have hm2 : MeasurableSet (f ⁻¹' S) := hfm hSm
  have hu := measure_union hdisj hm2 (μ := P)
  have hle : P (S ∪ f ⁻¹' S) ≤ 1 := prob_le_one
  rw [hpre] at hu
  have : (1 : ENNReal) / 2 + 1 / 2 < P S + P S := ENNReal.add_lt_add hmass hmass
  rw [ENNReal.add_halves] at this
  rw [← hu] at this
  exact absurd hle (not_le.2 this)
