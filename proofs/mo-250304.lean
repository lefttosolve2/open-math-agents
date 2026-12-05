import OMAStatements.S_mo_250304

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc
    _ ≤ ∑ j : Fin k, ‖v j‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact hu.sum_inner_products_le (v j)
    _ = k := by simp [hv.norm_eq_one]