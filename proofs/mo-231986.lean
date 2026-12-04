import OMAStatements.S_mo_231986
import Mathlib

open MeasureTheory Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_231986.main := by
  intro n E Ω φ s G _ _ hs hρ hGc hG0 hsup r hr
  obtain ⟨ρ, hρpos, hρΩ⟩ := hρ
  set m := min r 1 with hm
  have hmpos : 0 < m := lt_min hr one_pos
  have hc : ContinuousAt (fun x : E => x - G x) 0 := continuousAt_id.sub hGc
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 hc m hmpos
  have hδ : 0 < min δ1 ρ := lt_min hδ1 hρpos
  have hsub : ball (0 : E) (min δ1 ρ) ⊆ s '' ball 0 m := by
    intro x hx
    have hx1 : dist x 0 < δ1 := lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _)
    have hxΩ : x ∈ Ω := hρΩ (Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _)))
    have hξ : x - G x ∈ ball (0 : E) m := by
      have := hδ1' hx1
      simpa [hG0] using this
    have hξ1 : x - G x ∈ ball (0 : E) 1 :=
      Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hξ) (min_le_right _ _))
    refine ⟨x - G x, hξ, ?_⟩
    obtain ⟨hyΩ, hmax⟩ := hs (x - G x) hξ1
    set y := s (x - G x)
    have h1 := hmax x hxΩ
    have h2 := hsup x hxΩ y hyΩ
    have e1 : y - (x - G x) = (y - x) + G x := by abel
    have e2 : x - (x - G x) = G x := by abel
    rw [e1, e2, norm_add_sq_real] at h1
    have h3 : ‖y - x‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hδ) (measure_mono hsub)
