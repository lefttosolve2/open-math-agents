import OMAStatements.S_mo_471673

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x, f x] with hgdef
  have hg : ContinuousOn g (Set.Icc a b) := by
    have h : ContinuousOn (fun x : ℝ => (![x, f x] : Fin 2 → ℝ)) (Set.Icc a b) := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact continuousOn_id
      · simpa using hf
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_Icc.image_of_continuousOn hg) hr
  refine ⟨htf.toFinset, fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov ⟨x, hx, rfl⟩)
  exact ⟨c, htf.mem_toFinset.mpr hc, (Metric.mem_ball.mp hxc).le⟩
