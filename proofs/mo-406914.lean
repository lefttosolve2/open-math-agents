import OMAStatements.S_mo_406914

-- Problem: How to characterize the images of disk-algebra functions?
-- Upstream: formal-conjectures statements/mo-406914.lean:0 (declaration OMA.S_mo_406914.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/- Proof: on the open unit ball `f` is holomorphic, hence analytic; its imaginary part is
identically `0` there, so by the open mapping theorem (`AnalyticOnNhd.eq_const_of_im_eq_const`)
`f` is constant on the (open, connected) ball. The closed ball is the closure of the open ball
and `f` is continuous on it, so the same constant works on the whole closed ball. -/
theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hcont hdiff him
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hdiff.analyticOnNhd Metric.isOpen_ball
  obtain ⟨c, hc⟩ := han.eq_const_of_im_eq_const (c₀ := 0)
    (fun x hx => him x (Metric.ball_subset_closedBall hx)) Metric.isOpen_ball
    (Metric.isConnected_ball (by norm_num))
  refine ⟨c, fun z hz => ?_⟩
  have heq : Set.EqOn f (fun _ => c) (Metric.closedBall 0 1) :=
    Set.EqOn.of_subset_closure (fun x hx => hc x hx) hcont continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
  exact heq hz
