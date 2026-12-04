import OMAStatements.S_mo_332122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  simp only
  refine ⟨fun x y => by ring_nf, fun x y hx hx1 hy hy1 => ?_, by norm_num⟩
  rw [max_eq_right (by linarith)]
  norm_num
