import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk
  rintro ⟨m, hm⟩
  have h1 : 2 * k + 1 < m := by nlinarith
  have h2 : m < 2 * k + 2 := by nlinarith
  omega
