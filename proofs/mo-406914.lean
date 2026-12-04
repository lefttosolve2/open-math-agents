import OMAStatements.S_mo_406914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hc hd him
  have han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) :=
    hd.analyticOnNhd Metric.isOpen_ball
  have hconn : IsConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  have him' : ∀ x ∈ Metric.ball (0 : ℂ) 1, (f x).im = (0 : ℝ) := fun x hx =>
    him x (Metric.ball_subset_closedBall hx)
  obtain ⟨c, hcst⟩ := han.eq_const_of_im_eq_const him' Metric.isOpen_ball hconn
  refine ⟨c, ?_⟩
  have hEq : Set.EqOn f (fun _ => c) (Metric.ball (0 : ℂ) 1) := fun z hz => hcst z hz
  have hts : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hEq.of_subset_closure hc continuousOn_const Metric.ball_subset_closedBall hts
