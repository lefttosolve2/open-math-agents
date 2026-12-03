import OMAStatements.S_mo_218699

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  simp only
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ] <;> ring
