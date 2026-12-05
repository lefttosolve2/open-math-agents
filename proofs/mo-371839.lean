import OMAStatements.S_mo_371839

-- Problem: Etale maps from smooth affinoids to balls
-- Upstream: formal-conjectures statements/mo-371839.lean:0 (declaration OMA.S_mo_371839.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_371839

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  intro K _ _ _
  rintro ⟨n, f, h0, h1⟩
  obtain ⟨_, L0, _, _⟩ := h0 ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  obtain ⟨_, L1, _, _⟩ := h1 ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  let e : Coord K 0 ≃L[K] Coord K 1 := L0.trans L1.symm
  have hzero : e.symm (fun _ => (1 : K)) = 0 := funext (fun i => Fin.elim0 i)
  have h10 : (fun _ : Fin 1 => (1 : K)) = 0 := by
    calc
      (fun _ : Fin 1 => (1 : K)) = e (e.symm (fun _ => (1 : K))) := (e.apply_symm_apply _).symm
      _ = e 0 := by rw [hzero]
      _ = 0 := map_zero e
  exact one_ne_zero (congrFun h10 0)
