import OMAStatements.S_mo_218699

namespace OMA.P_mo_218699

open OMA.S_mo_218699 Matrix

theorem solution :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1/2; 1/2, 0]
    (∀ k : ℕ, (Q ^ k) *ᵥ (fun _ => 1) = (1 / 2 : ℝ) ^ k • (fun _ => 1)) ∧
    (∀ k : ℕ, (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1)) := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
  have hQ1 : Q *ᵥ (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQ1, smul_smul, pow_succ]
  · intro k
    rw [pow_succ]
    ring

end OMA.P_mo_218699

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := OMA.P_mo_218699.solution
