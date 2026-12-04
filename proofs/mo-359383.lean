import OMAStatements.S_mo_359383

-- Problem: Analogous $H^1$-space for pseudo inner products
-- Upstream: formal-conjectures statements/mo-359383.lean:0 (declaration OMA.S_mo_359383.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_359383.main := by
  intro Ω _ _ hpos hfin h
  have key := h (fun x => x 0) (contDiff_apply ℝ ℝ 0)
  have h0 : ∀ x, OMA.S_mo_359383.coordDeriv (fun x => x 0) 0 x = 1 := by
    intro x; simp [OMA.S_mo_359383.coordDeriv]
  have h1 : ∀ x (i : Fin 3), OMA.S_mo_359383.coordDeriv (fun x => x 0) i.succ x = 0 := by
    intro x i
    simp [OMA.S_mo_359383.coordDeriv, (Fin.succ_ne_zero i).symm]
  simp only [OMA.S_mo_359383.energy, h0, h1] at key
  simp at key
  have : 0 < (MeasureTheory.volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  simp [MeasureTheory.measureReal_def] at key
  linarith

