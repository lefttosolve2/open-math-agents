import OMAReductions.R_Transcendental_exp_add_pi_transcendental_R1

/-!
If the pair (exp 1 + pi, pi) is algebraically independent over the rationals, then
exp 1 + pi is transcendental over the rationals: every member of an algebraically
independent family is transcendental (Mathlib `AlgebraicIndependent.transcendental`),
applied to coordinate 0.
-/

theorem OMA.solution : OMA.R_Transcendental_exp_add_pi_transcendental_R1.H2 := by
  intro h
  exact h.transcendental 0
