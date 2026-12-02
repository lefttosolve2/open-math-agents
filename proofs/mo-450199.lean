import OMAStatements.S_mo_450199
import Mathlib

open OMA.S_mo_450199

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hv : v 1 0 (-1) 1 = fun x : ℝ => (1-x^2)/2 := by
    funext x
    norm_num [v]
    ring
  have hd : deriv (v 1 0 (-1) 1) = fun x : ℝ => -x := by
    funext x
    rw [hv]
    have hh := (((hasDerivAt_id x).fun_pow 2).const_sub 1).div_const 2
    convert hh.deriv using 1 <;> norm_num <;> ring
  have hdd : deriv (fun x : ℝ => -x) 0 = -1 := (hasDerivAt_id (0 : ℝ)).neg.deriv
  have hz := h 1 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num) 0
    (by norm_num : (0:ℝ) ∈ Set.Icc (-1) 1)
  rw [hd, hdd, hv] at hz
  norm_num at hz
