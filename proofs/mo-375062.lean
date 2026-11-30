import OMAStatements.S_mo_375062

open OMA.S_mo_375062
open scoped BigOperators

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  intro Ω _ μ _ Xn X _ _ hmn hm huniform hmargin
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hm hmn
  filter_upwards [huniform, hmargin] with ω hω hωmargin
  rcases hωmargin with ⟨c, hc, hsurvive⟩ | ⟨t, ht⟩
  · have hX : ω ∈ NeverHits X := by
      intro t
      exact (mul_pos hc (by positivity)).trans_le (hsurvive t)
    filter_upwards [hω (c / 2) (by positivity)] with n hn
    refine iff_of_true (fun t => ?_) hX
    have hbound := (abs_le.mp (hn t)).1
    have hpos : 0 < (c / 2) * (1 + (t : ℝ)) := by positivity
    linarith [hsurvive t]
  · have hX : ω ∉ NeverHits X := fun h => (not_lt_of_ge (h t).le) ht
    let ε := -X ω t / (2 * (1 + (t : ℝ)))
    have hden : 0 < (1 + (t : ℝ)) := by positivity
    have hε : 0 < ε := div_pos (neg_pos.mpr ht) (by positivity)
    have heq : ε * (1 + (t : ℝ)) = -X ω t / 2 := by
      dsimp only [ε]
      field_simp
    filter_upwards [hω ε hε] with n hn
    refine iff_of_false (fun h => ?_) hX
    have hp := h t
    have hbound := (abs_le.mp (hn t)).2
    rw [heq] at hbound
    linarith
