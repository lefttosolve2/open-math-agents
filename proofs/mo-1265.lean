import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : 2 * k < m := by
    by_contra h
    push Not at h
    have : m ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h2 : m < 2 * k + 2 := by
    by_contra h
    push Not at h
    have : (2 * k + 2) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h3 : m = 2 * k + 1 := by omega
  subst h3
  ring_nf at hm
  omega
