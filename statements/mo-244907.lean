import Mathlib

open Submodule

namespace OMA.S_mo_244907

/-- A linear criterion for the lifted vectors to span the product. Equivalently,
the only pair of linear functionals satisfying the displayed homogeneous
system is the zero pair. The family may have infinitely many indices. -/
theorem main :
    ∀ (ι : Type) (n : ℕ) (v : ι → Fin n → ℝ) (a : ι → ℝ),
      span ℝ (Set.range (fun i => (v i, a i • v i))) = ⊤ ↔
        ∀ (f g : (Fin n → ℝ) →ₗ[ℝ] ℝ),
          (∀ i, f (v i) + a i * g (v i) = 0) → f = 0 ∧ g = 0 := by
  sorry

end OMA.S_mo_244907
