import OMAStatements.S_mo_257399
import Mathlib

private lemma angle_bound (a b : ℂ) : OMA.S_mo_257399.e a b ≤ 1 / 2 := by
  unfold OMA.S_mo_257399.e
  apply (div_le_iff₀ (by positivity)).2
  have h := abs_le.mpr (And.intro (Complex.neg_pi_lt_arg (b / a)).le (Complex.arg_le_pi (b / a)))
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hb := angle_bound (Complex.exp (Real.pi / 4 * Complex.I)) (-Complex.I)
  rw [h] at hb
  linarith [Real.pi_gt_three]
