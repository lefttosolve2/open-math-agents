import OMAStatements.S_mo_406914

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hcont hdiff him
  obtain ⟨c, hc⟩ := (hdiff.analyticOnNhd isOpen_ball).eq_const_of_im_eq_const
    (fun z hz => him z (ball_subset_closedBall hz)) isOpen_ball
    (isConnected_ball zero_lt_one)
  have hclosure : closure (ball (0 : ℂ) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  refine ⟨c, ?_⟩
  rw [← hclosure]
  refine ContinuousWithinAt.eqOn_const_closure ?_ hc
  intro z hz
  rw [hclosure] at hz
  exact (hcont z hz).mono ball_subset_closedBall
