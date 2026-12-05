import OMAStatements.S_mo_342379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by

  intro ε a b c d h0 h1 h2 h3 h4 h5
  have q3 : |a * d * (b * c)| ≤ ε * ε := by
    rw [abs_mul]
    exact mul_le_mul h3 h4 (abs_nonneg _) h0
  rw [abs_le] at h2 h5
  have e : (a*c)*(b*d) = (a*d)*(b*c) := by ring
  have p1 : 1/2 < a*c := by linarith
  have p2 : 1/2 < b*d := by linarith
  have p3 : 1/4 < (a*c)*(b*d) := by nlinarith
  have p4 : (a*d)*(b*c) ≤ ε * ε := (le_abs_self _).trans q3
  have p5 : ε * ε < 1/4 := by nlinarith
  linarith
