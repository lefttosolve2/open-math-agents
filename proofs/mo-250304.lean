import OMAStatements.S_mo_250304
import Mathlib

open scoped InnerProductSpace

 theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E instE instIP k u v hu hv
  calc
    (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖^2) ≤ ∑ j : Fin k, ‖v j‖ ^ 2 := by
      exact Finset.sum_le_sum (fun j _ => by
        simpa using (Orthonormal.sum_inner_products_le (v j) hu (s := Finset.univ)))
    _ = k := by
      simp [hv.norm_eq_one]
