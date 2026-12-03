import OMAStatements.S_mo_250304

namespace OMA.P_mo_250304
open OMA.S_mo_250304 
open scoped InnerProductSpace

theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (u v : Fin k → E), Orthonormal ℝ u → Orthonormal ℝ v →
    (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖^2) ≤ k := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2)
      ≤ ∑ j : Fin k, ‖v j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact hu.sum_inner_products_le (v j)
    _ = ∑ _j : Fin k, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hv.1 j, one_pow]
    _ = (k : ℝ) := by simp

end OMA.P_mo_250304

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := OMA.P_mo_250304.solution
