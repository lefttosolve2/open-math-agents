import OMAStatements.S_mo_218699

-- Problem: mo-218699
-- Upstream: formal-conjectures statements/mo-218699.lean (declaration OMA.S_mo_218699.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Q times the all-ones vector is half of it; induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have hQ : Q.mulVec (fun _ => (1:ℝ)) = (1 / 2 : ℝ) • (fun _ => (1:ℝ)) := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ Q k, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
