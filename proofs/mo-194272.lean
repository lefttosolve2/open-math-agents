import OMAStatements.S_mo_194272
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  constructor
  · intro v hv
    rcases le_total v 0 with h | h
    · rw [abs_of_nonpos h] at hv; right; omega
    · rw [abs_of_nonneg h] at hv; left; omega
  · intro a b
    rw [Real.volume_Icc]
    rcases le_total (-a) b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ a+b)]
      congr 1; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith : a+b ≤ 0)]
      congr 1; ring