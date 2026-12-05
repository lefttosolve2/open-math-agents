import OMAStatements.S_mo_218699

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have : Matrix.mulVec Q (fun _ => (1:ℝ)) = (1/2 : ℝ) • (fun _ => 1) := by
      ext i; fin_cases i <;> simp [Q, Matrix.vecHead, Matrix.vecTail]
    rw [this, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
