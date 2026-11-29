import Mathlib

/-!
# Every square matrix over a field is similar to its transpose

Source: https://mathoverflow.net/questions/122345

The question quotes the classical theorem: an n × n matrix A over a field F is similar to its
transpose, i.e. A = P Aᵀ P⁻¹ for some invertible P. (The question asks for an elementary proof;
the statement formalized here is the theorem itself.)
-/

namespace OMA.S_mo_122345

theorem main : ∀ (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ A = P * A.transpose * P⁻¹ := by
  sorry

end OMA.S_mo_122345
