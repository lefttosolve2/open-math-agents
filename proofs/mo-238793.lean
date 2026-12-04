import OMAStatements.S_mo_238793

namespace OMA.P_mo_238793
open OMA.S_mo_238793

theorem solution : ∃ x₁ x₂ : ℤ, ∃ k : ℕ,
    3*x₁+2*x₂ ≤ 1000 ∧ 17*x₂-x₁ ≤ 5 ∧ 2*x₁+5*x₂ = 2^k := by
  exact ⟨1, 0, 1, by norm_num⟩

end OMA.P_mo_238793

theorem OMA.solution : type_of% @OMA.S_mo_238793.main := OMA.P_mo_238793.solution
