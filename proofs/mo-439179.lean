import OMAStatements.S_mo_439179

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  classical
  intro X _ _ f hf
  have balls : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε = {x} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set X)) x (Set.mem_singleton x)
    exact ⟨ε, hε, Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))⟩
  choose r hr using balls
  refine ⟨r, hr, Finset.sum_eq_zero ?_⟩
  intro x _
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (ne_of_gt (hf x))]
