import OMAStatements.S_mse_2202834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2202834.main := by
  intro k
  induction k with
  | zero =>
    funext x
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h : HasDerivAt (fun x => Real.sin (x + k * Real.pi / 2)) (Real.cos (x + k * Real.pi / 2)) x := by
      have := ((hasDerivAt_id x).add_const (k * Real.pi / 2)).sin
      simpa using this
    rw [h.deriv]
    push_cast
    rw [show x + (k + 1) * Real.pi / 2 = (x + k * Real.pi / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
