import OMAStatements.S_mo_290245
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

open OMA.S_mo_290245

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hAt := h 1 2 (-2) 1 1 1 1 1 (by norm_num) (by norm_num) 0 (by norm_num [line])
  have hi : HasDerivAt (fun x : ℝ => (-1) * x + 1) (-1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)).add_const 1)
  have he : line 1 2 1 1 = fun x : ℝ => (-1) * x + 1 := by
    funext x
    norm_num [line]
  rw [he, hi.deriv] at hAt
  norm_num at hAt
