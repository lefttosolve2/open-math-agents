import OMAStatements.S_mo_406914
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hc hd hr
  obtain ⟨c, hcball⟩ := AnalyticOnNhd.eq_const_of_im_eq_const
    (hd.analyticOnNhd isOpen_ball) (fun z hz => hr z (ball_subset_closedBall hz))
    isOpen_ball (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1))
  refine ⟨c, ?_⟩
  have heq : Set.EqOn f (fun _ => c) (ball 0 1) := hcball
  apply heq.of_subset_closure hc continuousOn_const ball_subset_closedBall
  rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]