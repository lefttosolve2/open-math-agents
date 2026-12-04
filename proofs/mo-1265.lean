import OMAStatements.S_mo_1265
import Mathlib

-- 2k(2k+3) lies strictly between the consecutive squares (2k+1)^2 and (2k+2)^2.

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : 2 * k + 1 < m := by
    by_contra h
    push_neg at h
    have : m ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h2 : m < 2 * k + 2 := by
    by_contra h
    push_neg at h
    have : (2 * k + 2) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  omega
