import OMAStatements.S_arxiv_2112_03567
import Mathlib

/-!
For a real `x` and positive integers `j, k`, the number `j * x + k` is irrational exactly when
`x` is: adding an integer and multiplying by a nonzero integer both preserve (ir)rationality.
Apply this with `x = π / β`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567.main := by
  intro β _ j k hj _
  rw [irrational_add_natCast_iff]
  exact irrational_natCast_mul_iff.trans (and_iff_right hj.ne')
