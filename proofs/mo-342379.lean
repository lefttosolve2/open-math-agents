import OMAStatements.S_mo_342379
import Mathlib

/-!
`a*c > 1/2` and `b*d > 1/2`, so `(a*c)*(b*d) > 1/4`; but `(a*c)*(b*d) = (a*d)*(b*c)` has absolute
value at most `ε^2 < 1/4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d hε0 hε h1 h2 h3 h4
  have k1 := (abs_le.1 h1).2
  have k4 := (abs_le.1 h4).2
  have hm : |a * d * (b * c)| ≤ ε * ε := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) hε0
  have hle := (abs_le.1 hm).2
  have hac : 1 / 2 < a * c := by linarith
  have hbd : 1 / 2 < b * d := by linarith
  have hq := mul_lt_mul'' hac hbd (by norm_num) (by norm_num)
  have he := mul_lt_mul'' hε hε hε0 hε0
  nlinarith
