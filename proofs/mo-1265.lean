import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2*k+1)^2 < m^2 := by rw [← hm]; nlinarith
  have h2 : m^2 < (2*k+2)^2 := by rw [← hm]; nlinarith
  have h3 := (Nat.pow_lt_pow_iff_left (by norm_num)).mp h1
  have h4 := (Nat.pow_lt_pow_iff_left (by norm_num)).mp h2
  omega
