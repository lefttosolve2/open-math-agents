import OMAStatements.S_mo_218699

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨fun k => ?_, fun k => by ring⟩
  have hQ : Matrix.mulVec Q (fun _ => (1:ℝ)) = (1 / 2 : ℝ) • (fun _ => (1:ℝ)) := by
    funext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ Q k, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ' (1 / 2 : ℝ) k]
