import OMAReductions.R_Irrational_irrational_e_times_pi_R1

/-!
If e * pi is transcendental over the rationals then it is irrational: a rational
number is a root of a linear rational polynomial, so it is algebraic. We apply
Mathlib's `Transcendental.irrational`.
-/

theorem OMA.solution : OMA.R_Irrational_irrational_e_times_pi_R1.H2 := by
  intro h
  exact h.irrational
