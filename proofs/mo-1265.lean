import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := fun k hk ⟨m, hm⟩ => by
  have h1 : 2 * k + 1 < m := by by_contra! h; nlinarith [Nat.pow_le_pow_left h 2]
  have h2 : m < 2 * k + 2 := by by_contra! h; nlinarith [Nat.pow_le_pow_left h 2]
  omega
