import OMAStatements.S_mo_283646
import Mathlib

private lemma spaceDeriv (t : ℝ) : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
  funext y
  simpa using (((hasDerivAt_id y).pow 2).sub_const t).deriv

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  rw [spaceDeriv]
  have ht := ((hasDerivAt_id t).const_sub (x ^ 2)).deriv
  have hx := ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
  change deriv (fun s : ℝ => x ^ 2 - s) t = -1 at ht
  change deriv (fun y : ℝ => 2 * y) x = 2 * 1 at hx
  rw [ht, hx]
  norm_num
