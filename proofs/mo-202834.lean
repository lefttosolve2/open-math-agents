import OMAStatements.S_mo_202834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  have h : (w - z) * σ (w - z) = (z - w) * σ (z - w) := by
    rw [← neg_sub z w, map_neg, neg_mul_neg]
  rw [h, mul_comm (w - σ w)]
