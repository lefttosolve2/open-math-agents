import OMAStatements.S_mo_262988
import Mathlib

/-!
# mo-262988: the geometric mean is the midpoint in logarithmic scale

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/262988

Proof sketch. `log √(ab) = (log a + log b) / 2`, so both differences equal
`(log b - log a) / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262988.main := by
  intro a b ha hb
  have h : Real.log (Real.sqrt (a * b)) = (Real.log a + Real.log b) / 2 := by
    rw [Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']
  rw [h]
  congr 1
  ring
