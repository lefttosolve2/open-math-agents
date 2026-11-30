import Mathlib

open Matrix
open scoped Matrix

namespace OMA.S_mo_138162

/-- A Gram-matrix formula for a feasible pencil, including dependent
coefficient matrices. Select independent columns from the flattened
coefficient matrices and use zero on the discarded coordinates. -/
theorem main : ∀ (n m : ℕ) (A₀ P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ), P.PosSemidef →
    (∃ x : Fin m → ℝ, A₀ + ∑ i, x i • A i = P) →
    ∃ (S : Finset (Fin m)) (x : Fin m → ℝ),
      let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
      IsUnit (Bᵀ * B).det ∧
      (∀ i : S, x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (fun p => (P - A₀) p.1 p.2)) i) ∧
      (∀ i ∉ S, x i = 0) ∧ A₀ + ∑ i, x i • A i = P := by
  sorry

end OMA.S_mo_138162
