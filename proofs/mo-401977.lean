import OMAStatements.S_mo_401977
import Mathlib

open scoped ContDiff
open Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_401977.main := by
  intro f h hf hh a b U hU hbU hab
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hbU
  have hd : 0 < dist a b := dist_pos.mpr hab.symm
  set R := min ε (dist a b / 2) with hRdef
  have hR : 0 < R := lt_min hε (half_pos hd)
  have hRε : R ≤ ε := min_le_left _ _
  have hRd : R ≤ dist a b / 2 := min_le_right _ _
  let φ : ContDiffBump b := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨fun x => φ x * h x + (1 - φ x) * f x, ?_, ?_, ?_, ?_⟩
  · exact (φ.contDiff.mul hh).add ((contDiff_const.sub φ.contDiff).mul hf)
  · filter_upwards [Metric.ball_mem_nhds b (half_pos hR)] with x hx
    have : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [this]
  · intro x hx
    have hxb : R ≤ dist x b := by
      by_contra hlt
      push_neg at hlt
      exact hx (hball (lt_of_lt_of_le hlt hRε))
    have : φ x = 0 := φ.zero_of_le_dist hxb
    simp [this]
  · intro n
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [Metric.ball_mem_nhds a (half_pos hd)] with x hx
    have hxb : R ≤ dist x b := by
      have := dist_triangle a x b
      rw [mem_ball, dist_comm] at hx
      linarith
    have : φ x = 0 := φ.zero_of_le_dist hxb
    simp [this]
