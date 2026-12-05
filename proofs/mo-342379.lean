import OMAStatements.S_mo_342379
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 hac had hbc hbd
  have h2 := abs_le.mp hac
  have h3 := abs_le.mp hbd
  have h4 : (a*d)*(b*c) ≤ ε * ε := by
    calc (a*d)*(b*c) ≤ |a*d| * |b*c| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ ε * ε := mul_le_mul had hbc (abs_nonneg _) h0
  have h5 : (1/2 : ℝ) * (1/2) < (a*c)*(b*d) :=
    mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
  have e : (a*c)*(b*d) = (a*d)*(b*c) := by ring
  rw [e] at h5
  nlinarith
