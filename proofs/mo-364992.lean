import OMAStatements.S_mo_364992
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : d * (2 * x - d) = 0 := by linear_combination h1 - h2
    have hx : x = d / 2 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    subst hx
    have h4 : (y - Real.sqrt (1 - d ^ 2 / 4)) * (y + Real.sqrt (1 - d ^ 2 / 4)) = 0 := by
      linear_combination h1 - hs
    rcases mul_eq_zero.1 h4 with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨rfl, hy | hy⟩ <;> rw [hy] <;> constructor <;> linear_combination hs
