import OMAStatements.S_mo_37968
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, dist_eq_norm,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring
