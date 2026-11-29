import OMAStatements.S_mo_233808

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_233808.main := by
  constructor
  · have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.1) Set.univ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
    have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.2) Set.univ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ
    exact ((h1.pow 2).add (h2.pow 2)).analyticOn
  · ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
