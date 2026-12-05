import OMAStatements.S_mo_247882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by

  refine ⟨?_, by norm_num⟩
  intro x y u v hx hx1 hy hy1 hu hu1 hv hv1
  have h1 : (x - u) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h2 : (y - v) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith
