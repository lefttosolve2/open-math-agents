import OMAStatements.S_mo_254454

-- Problem: mo-254454
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hP h i
    exact (hP i).mem_of_tendsto hx (Filter.eventually_atTop.2 ⟨i, fun j hj => h i j hj⟩)
  · intro V G v
    constructor
    · intro h y z hy hz
      exact Subtype.ext (h y.1 z.1 hy hz)
    · intro h y z hy hz
      have hy' : y ∈ G.ball v 2 := by
        rw [SimpleGraph.ball_two]
        exact Or.inr hy
      have hz' : z ∈ G.ball v 2 := by
        rw [SimpleGraph.ball_two]
        exact Or.inr hz
      exact congrArg Subtype.val (h ⟨y, hy'⟩ ⟨z, hz'⟩ hy hz)
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, Nat.one_pos, ?_, 1, ?_⟩
    · intro v hv
      have hv0 : v = 0 := by simpa using hv
      subst hv0
      intro y z hy hz
      rw [SimpleGraph.pathGraph_adj] at hy hz
      have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
      rw [e0] at hy hz
      apply Fin.ext
      omega
    · intro h
      have h02 := h 0 2 (SimpleGraph.pathGraph_adj.2 (by decide)) (SimpleGraph.pathGraph_adj.2 (by decide))
      exact absurd h02 (by decide)
