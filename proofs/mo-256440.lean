import OMAStatements.S_mo_256440

namespace OMA.P_mo_256440
open OMA.S_mo_256440

theorem solution : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
  (∑ i ∈ Finset.range (k+1), A^i) * (A-1) = A^(k+1)-1 ∧
  (A-1) * (∑ i ∈ Finset.range (k+1), A^i) = A^(k+1)-1 := by
  intro n k A
  exact ⟨geom_sum_mul A (k + 1), mul_geom_sum A (k + 1)⟩

end OMA.P_mo_256440

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := OMA.P_mo_256440.solution
