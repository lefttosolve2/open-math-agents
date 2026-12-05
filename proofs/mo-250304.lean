import OMAStatements.S_mo_250304
import Mathlib

/-!
For each j, Bessel's inequality for the orthonormal family u applied to v j bounds the inner sum
by the squared norm of v j, which is 1. Summing over the k indices j gives at most k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖inner ℝ (u i) (v j)‖ ^ 2) ≤ ∑ _j : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          have h := hu.sum_inner_products_le (s := Finset.univ) (x := v j)
          rwa [hv.1 j, one_pow] at h
    _ = k := by simp
