import OMAStatements.S_mo_406914
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_406914.main := fun f hc hd him => by
  have han : AnalyticOnNhd ℂ f (Metric.ball (0:ℂ) 1) := hd.analyticOnNhd Metric.isOpen_ball
  have hpre : IsPreconnected (Metric.ball (0:ℂ) 1) := (convex_ball (0:ℂ) 1).isPreconnected
  have hconst : ∃ w, ∀ z ∈ Metric.ball (0:ℂ) 1, f z = w := by
    rcases han.is_constant_or_isOpen hpre with h | h
    · exact h
    · exfalso
      have ho : IsOpen (f '' Metric.ball (0:ℂ) 1) := h _ subset_rfl Metric.isOpen_ball
      have h0 : f 0 ∈ f '' Metric.ball (0:ℂ) 1 := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (f 0) h0
      have hw : f 0 + ((ε/2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (f 0) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      obtain ⟨z, hz, hzw⟩ := hball hw
      have h1 := him z (Metric.ball_subset_closedBall hz)
      have h2 := him 0 (Metric.mem_closedBall_self zero_le_one)
      have h3 : (f 0 + ((ε/2 : ℝ) : ℂ) * Complex.I).im = ε/2 := by simp [h2]
      rw [← hzw, h1] at h3
      linarith
  obtain ⟨w, hw⟩ := hconst
  have heq : Set.EqOn f (fun _ => w) (Metric.ball (0:ℂ) 1) := fun z hz => hw z hz
  have hall := heq.of_subset_closure hc continuousOn_const Metric.ball_subset_closedBall
    (closure_ball (0:ℂ) one_ne_zero).ge
  exact ⟨w, fun z hz => hall hz⟩
