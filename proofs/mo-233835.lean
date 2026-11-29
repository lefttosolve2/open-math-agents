import OMAStatements.S_mo_233835
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_233835.main := by
  intro f hf
  have hX : (X : ℤ[X]).natDegree < f.natDegree := by rw [natDegree_X]; omega
  refine ⟨?_, ?_⟩
  · have h := sub_dvd_eval_sub (f + X) (X : ℤ[X]) (f.map C)
    rw [eval_map, eval_map] at h
    change f + X - X ∣ f.comp (f + X) - f.comp X at h
    rw [comp_X, add_sub_cancel_right] at h
    exact dvd_sub_self_right.1 h
  · rw [natDegree_comp, natDegree_add_eq_left_of_natDegree_lt hX, sq]
