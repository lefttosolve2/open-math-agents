import OMAStatements.S_mo_250304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖inner ℝ (u i) (v j)‖ ^ 2)
      ≤ ∑ _j : Fin k, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have h := hu.sum_inner_products_le (v j) (s := Finset.univ)
        rw [hv.norm_eq_one j] at h
        simpa using h
    _ = (k : ℝ) := by simp
