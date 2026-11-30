import OMAReductions.R_oeis_a384228_R1
import Mathlib

/-! Both 128 * 9 - 1 = 1151 and 128 * 9 + 1 = 1153 are prime. -/

theorem OMA.solution : OMA.R_oeis_a384228_R1.H2 := by
  rintro k rfl
  constructor
  · show (128 * 3 ^ 2 - 1).Prime
    norm_num
  · show (128 * 3 ^ 2 + 1).Prime
    norm_num
