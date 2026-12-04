import OMAStatements.S_mo_301313

namespace OMA.P_mo_301313
open OMA.S_mo_301313

theorem solution : ∀ (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℤ),
  (∀ j, A 0 j = 0 ∨ A 0 j = 1 ∨ A 0 j = -1) → A.IsTotallyUnimodular := by
  intro n A hA k f g hf _
  match k with
  | 0 =>
    refine ⟨1, ?_⟩
    simp
  | 1 =>
    have hdet : (A.submatrix f g).det = A 0 (g 0) := by
      simp [Matrix.det_unique, Subsingleton.elim (f 0) 0]
    rw [hdet]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2 =>
    have heq : (0 : Fin (k + 2)) = 1 := hf (Subsingleton.elim (f 0) (f 1))
    have h01 : ((0 : Fin (k + 2)) : ℕ) = ((1 : Fin (k + 2)) : ℕ) := congrArg Fin.val heq
    simp at h01

end OMA.P_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := OMA.P_mo_301313.solution
