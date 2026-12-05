import OMAStatements.S_mo_218699

open OMA.S_mo_218699

namespace OMA.P_mo_218699
end OMA.P_mo_218699

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have hQ : Q.mulVec (fun _ => (1:ℝ)) = (1/2:ℝ) • (fun _ => (1:ℝ)) := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  · intro k
    rw [pow_succ]
    ring
