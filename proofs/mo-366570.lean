import OMAStatements.S_mo_366570
import Mathlib

open OMA.S_mo_366570

private lemma scalarDer (a b c d : ℝ) : HasDerivAt (fun t : ℝ => a + t * b + t * (c + t * d)) (b + c) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id 0).mul_const b)).add ((hasDerivAt_id 0).mul ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id 0).mul_const d)))
  aesop

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  apply hasDerivAt_pi.mpr
  intro i
  have h (u v w : V n) := scalarDer (b u (b v w) i) (b u (c v w) i) (c u (b v w) i) (c u (c v w) i)
  simpa only [jac, deform, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using ((h x y z).fun_add (h y z x)).fun_add (h z x y)
