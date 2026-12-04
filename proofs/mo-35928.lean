import OMAStatements.S_mo_35928
import Mathlib

open OMA.S_mo_35928


theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hs : 0 < x + y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hs (by norm_num)]; nlinarith [sq_nonneg (x - y)]
  · rw [div_eq_div_iff hs.ne' (by norm_num)]
    constructor
    · intro h
      have h2 : (x - y)^2 = 0 := by linear_combination -h
      have := (pow_eq_zero_iff two_ne_zero).mp h2
      linarith
    · intro h; subst h; ring
