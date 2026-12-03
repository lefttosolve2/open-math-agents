import OMAStatements.S_mo_162066

namespace OMA.P_mo_162066

open OMA.S_mo_162066

theorem solution : ∀ (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℂ)
    (Q : Matrix (Fin q) (Fin q) ℂ),
    (∃ (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin p) ℂ),
      P = A*B ∧ Q = B*A) → Matrix.trace P = Matrix.trace Q := by
  rintro p q P Q ⟨A, B, rfl, rfl⟩
  exact Matrix.trace_mul_comm A B

end OMA.P_mo_162066

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := OMA.P_mo_162066.solution
