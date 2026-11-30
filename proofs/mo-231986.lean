import OMAStatements.S_mo_231986

open OMA.S_mo_231986
open scoped BigOperators

open MeasureTheory Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_231986.main := by
  intro n E Ω φ s G _ _ hsel hΩ hc hzero hs r hr
  obtain ⟨ρ, hρ, hsub⟩ := hΩ
  let F : E → E := fun x => x - G x
  have hF : ContinuousAt F 0 := continuousAt_id.sub hc
  have hFzero : F 0 = 0 := by simp [F, hzero]
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp hF (min r 1) (lt_min hr zero_lt_one)
  have he : 0 < min ρ δ := lt_min hρ hδ
  refine (measure_ball_pos volume (0 : E) he).trans_le (measure_mono ?_)
  intro x hx
  have hxΩ : x ∈ Ω := hsub (mem_ball.mpr ((mem_ball.mp hx).trans_le (min_le_left _ _)))
  have hxF : F x ∈ ball 0 (min r 1) := by
    rw [mem_ball, ← hFzero]
    exact hδF (mem_ball.mp hx |>.trans_le (min_le_right _ _))
  refine ⟨F x, hxF, ?_⟩
  have hF1 : F x ∈ ball 0 1 := mem_ball.mpr ((mem_ball.mp hxF).trans_le (min_le_right _ _))
  obtain ⟨hsy, hopt⟩ := hsel (F x) hF1
  have hcmp := hopt x hxΩ
  have hsupp := hs x hxΩ (s (F x)) hsy
  have hxx : x - F x = G x := by simp [F]
  have hyx : s (F x) - F x = (s (F x) - x) + G x := by dsimp [F]; abel
  rw [hxx, hyx, norm_add_sq_real] at hcmp
  have hnorm : ‖s (F x) - x‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (s (F x) - x)]))
