import OMAStatements.S_mo_381772
import Mathlib

/-! With `p = x^3 - 2xy` and `q = x^4 - 3x^2y + y^2` one has `x^4 - 2y^2 = 3x * p - 2 * q`. -/

theorem OMA.solution : type_of% @OMA.S_mo_381772.main := by
  intro x y p q
  have h : x ^ 4 - 2 * y ^ 2 = (3 * x) * p + (-2) * q := by
    simp only [p, q]
    ring
  rw [h]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
