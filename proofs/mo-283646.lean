import OMAStatements.S_mo_283646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have hA : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
    have h : HasDerivAt (fun s : ℝ => x ^ 2 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (x ^ 2)
    exact h.deriv
  have h1 : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    funext y
    have h : HasDerivAt (fun y : ℝ => y ^ 2 - t) (2 * y) y := by
      have h0 := (hasDerivAt_pow 2 y).sub_const t
      simpa using h0
    exact h.deriv
  have hB : deriv (deriv (fun y : ℝ => y ^ 2 - t)) x = 2 := by
    rw [h1]
    have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h.deriv
  rw [hA, hB]
  constructor <;> norm_num
