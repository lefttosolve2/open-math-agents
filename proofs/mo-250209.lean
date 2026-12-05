import OMAStatements.S_mo_250209

-- Problem: mo-250209
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t bS
  have : Module.Free S (TensorProduct R S B) := Module.free_of_flat_of_isLocalRing
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det,
    ← AlgHom.commutes (Algebra.lmul S (TensorProduct R S B)) t, ← map_sub]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h
    have h1 : (u : Module.End S (TensorProduct R S B))
        ((↑u⁻¹ : Module.End S (TensorProduct R S B)) 1) = 1 :=
      congrArg (fun φ : Module.End S (TensorProduct R S B) => φ 1) u.mul_inv
    rw [hu] at h1
    have h2 : (algebraMap S (TensorProduct R S B) t - bS) *
        ((↑u⁻¹ : Module.End S (TensorProduct R S B)) 1) = 1 := h1
    exact IsUnit.of_mul_eq_one _ h2
  · intro h
    exact h.map (Algebra.lmul S (TensorProduct R S B))
