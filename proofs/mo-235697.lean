import OMAStatements.S_mo_235697
import Mathlib

/-!
The numeric parts are direct computations. For the ball, `|-10 - c| ≤ r` gives `c + 10 ≤ r`
and `|10 - c| ≤ r` gives `10 - c ≤ r`; adding them gives `20 ≤ 2 r`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro c r h1 h2
  have a := abs_le.1 h1
  have b := abs_le.1 h2
  linarith [a.1, b.2]
