import OMAStatements.S_mo_262377
import Mathlib

/-! The additive group of the 2-adic numbers with its usual metric. For 1 < r < 2 the open ball
of radius r is the closed unit ball, which contains the two disjoint translates B(0,1) and B(1,1)
of the open unit ball; so the growth function jumps from h(B(0,1)) to at least 2 h(B(0,1)) right
after r = 1. -/

namespace OMA.P_mo_262377

open MeasureTheory Metric

lemma not_discrete : ¬ DiscreteTopology ℚ_[2] := by
  intro h
  have ho : IsOpen ({0} : Set ℚ_[2]) := isOpen_discrete _
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 rfl
  obtain ⟨x, hx0, hxε⟩ := NormedField.exists_norm_lt ℚ_[2] hε
  have : x ∈ ball (0 : ℚ_[2]) ε := by simpa using hxε
  have hx : x = 0 := hb this
  rw [hx, norm_zero] at hx0
  exact lt_irrefl _ hx0

lemma ball_eq (r : ℝ) (h1 : 1 < r) (h2 : r < 2) :
    ball (0 : ℚ_[2]) r = closedBall 0 1 := by
  ext x
  simp only [mem_ball, mem_closedBall, dist_zero_right]
  have key := Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0
  simp only [zpow_zero, zero_add, zpow_one] at key
  push_cast at key
  constructor
  · intro hx; exact key.mpr (lt_trans hx h2)
  · intro hx; exact lt_of_le_of_lt hx h1

lemma disj : Disjoint (ball (0 : ℚ_[2]) 1) (ball 1 1) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_ball, dist_zero_right] at hx
  rw [mem_ball, dist_eq_norm] at hx'
  have h := Padic.nonarchimedean x (-(x - 1))
  have e : x + -(x - 1) = 1 := by ring
  rw [e, norm_neg, norm_one] at h
  have : max ‖x‖ ‖x - 1‖ < 1 := max_lt hx hx'
  linarith

lemma sub_closed : ball (1 : ℚ_[2]) 1 ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_closedBall, dist_zero_right]
  have h := Padic.nonarchimedean (x - 1) 1
  have e : x - 1 + 1 = x := by ring
  rw [e, norm_one] at h
  exact h.trans (max_le hx.le le_rfl)

end OMA.P_mo_262377

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_262377.main := by
  let _ : MeasurableSpace ℚ_[2] := borel _
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, OMA.P_mo_262377.not_discrete,
    fun g x y => dist_add_left g x y, ?_⟩
  intro μ hμ hc
  set B := Metric.ball (0 : ℚ_[2]) 1
  have hBpos : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, by simp⟩
  have hBfin : μ B ≠ ⊤ := (measure_ball_lt_top).ne
  have ht : Filter.Tendsto (fun r : ℝ => μ (Metric.ball 0 r)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (μ B)) := (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : (fun r : ℝ => μ (Metric.ball (0 : ℚ_[2]) r)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun _ => μ (Metric.closedBall 0 1) := by
    have : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin 1 (Set.Ioi 1) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with r hr
    rw [OMA.P_mo_262377.ball_eq r hr.1 hr.2]
  have ht2 := ht.congr' hev
  have heq : μ (Metric.closedBall 0 1) = μ B := tendsto_nhds_unique tendsto_const_nhds ht2
  have hunion : μ B + μ B ≤ μ (Metric.closedBall 0 1) := by
    have h1 : μ (Metric.ball (1 : ℚ_[2]) 1) = μ B := Measure.addHaar_ball_center μ 1 1
    calc μ B + μ B = μ (B ∪ Metric.ball 1 1) := by
          rw [measure_union OMA.P_mo_262377.disj Metric.isOpen_ball.measurableSet, h1]
      _ ≤ μ (Metric.closedBall 0 1) := measure_mono
          (Set.union_subset Metric.ball_subset_closedBall OMA.P_mo_262377.sub_closed)
  rw [heq] at hunion
  have : μ B + μ B = μ B + 0 := le_antisymm (by simpa using hunion) (by simp)
  have := (ENNReal.add_right_inj hBfin).mp this
  exact hBpos.ne' this
