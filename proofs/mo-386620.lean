import OMAStatements.S_mo_386620

namespace OMA.P_mo_386620
open OMA.S_mo_386620

theorem solution :
  (∀ A B C : Mat, omega A B C = omega B C A ∧ omega A A C = 0 ∧ omega A B A = 0) ∧
  (∃ A B C : Mat, A.trace = 0 ∧ B.trace = 0 ∧ C.trace = 0 ∧ omega A B C = 1) := by
  have hcyc : ∀ A B C : Mat, omega A B C = omega B C A := by
    intro A B C
    dsimp only [omega]
    rw [sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (A * B * C).trace = (B * C * A).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    have h2 : (B * A * C).trace = (C * B * A).trace := by
      rw [Matrix.trace_mul_cycle]
    rw [h1, h2]
  constructor
  · intro A B C
    refine ⟨hcyc A B C, by simp [omega], ?_⟩
    rw [hcyc A B A, hcyc B A A]
    simp [omega]
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0],
            !![0, 0, 0; 0, 0, 0; 1, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
    simp [omega, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]

end OMA.P_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := OMA.P_mo_386620.solution
