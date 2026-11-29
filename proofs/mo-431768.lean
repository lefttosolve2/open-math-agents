import OMAStatements.S_mo_431768
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨fun x y hx hy => ?_, fun u hu => ?_, by simp⟩
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := real_inner_le_norm (x i) (y j)
    rw [hx i, hy j, mul_one] at h
    exact mul_le_of_le_one_right (hM i j) h
  · simp [real_inner_self_eq_norm_sq, hu]
