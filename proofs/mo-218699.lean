import OMAStatements.S_mo_218699

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  dsimp only
  have hQ : (!![0, (1 / 2 : ℝ); 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ => 1) =
      (1 / 2 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQ, smul_smul, pow_succ']
      rw [mul_comm]
  · intro k
    rw [pow_succ]
    ring