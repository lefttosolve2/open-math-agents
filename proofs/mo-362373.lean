import OMAStatements.S_mo_362373

namespace OMA.P_mo_362373
open OMA.S_mo_362373 
open scoped Kronecker

theorem solution : ∀ (K : Type) [Field K] (m n : ℕ)
    (A A' : Matrix (Fin m) (Fin m) K) (B B' : Matrix (Fin n) (Fin n) K)
    (a b : K), a ≠ 0 → b ≠ 0 →
    ((A * A') ⊗ₖ (B * B') = (A ⊗ₖ B) * (A' ⊗ₖ B')) ∧
    (∃ c : K, c ≠ 0 ∧ (a • A) ⊗ₖ (b • B) = c • (A ⊗ₖ B)) := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨Matrix.mul_kronecker_mul A A' B B', a * b, mul_ne_zero ha hb, ?_⟩
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end OMA.P_mo_362373

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := OMA.P_mo_362373.solution
