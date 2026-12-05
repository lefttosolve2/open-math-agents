import OMAReductions.R_oeis_a329931_R2_H1_R1
import Mathlib

/-! `2731` is prime and lies strictly between `14 ^ 3 - 14 = 2730` and `14 ^ 3 = 2744`. -/

theorem OMA.solution : OMA.R_oeis_a329931_R2_H1_R1.H1 :=
  ⟨2731, by norm_num, by norm_num, by norm_num⟩
