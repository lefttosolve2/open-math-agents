import OMAStatements.S_mo_250304
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖^2) ≤ ∑ j : Fin k, (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := hu.sum_inner_products_le (x := v j) (s := Finset.univ)
        rw [hv.1 j] at this; simpa using this
    _ = k := by simp
