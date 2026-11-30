import OMAStatements.S_mo_250304
import Mathlib

open OMA.S_mo_250304
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖^2) ≤ ∑ j : Fin k, ‖v j‖^2 :=
        Finset.sum_le_sum fun j _ => hu.sum_inner_products_le (v j)
    _ = k := by simp [hv.1]
