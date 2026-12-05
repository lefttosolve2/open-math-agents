import OMAStatements.S_mo_218699

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have half : Q *ᵥ (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => 1) := by
    funext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, half, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm (1 / 2 : ℝ)]
  · intro k
    rw [pow_succ]
    ring
