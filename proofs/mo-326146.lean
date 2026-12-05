import OMAStatements.S_mo_326146

-- Problem: mo-326146
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let L : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * OMA.S_mo_326146.monomials (p i) j
      map_add' := by
        intro a b
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hk
  exact ⟨c, hc0, fun i => congrFun (LinearMap.mem_ker.1 hc) i⟩
