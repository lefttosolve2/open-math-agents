import OMAStatements.S_mse_1615952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1615952.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  apply (ZMod.natCast_eq_zero_iff _ 4).mp
  push_cast
  rw [show (5 : ZMod 4) = 1 from rfl, show (7 : ZMod 4) = -1 from rfl, one_pow, Odd.neg_one_pow ⟨m, rfl⟩]
  ring
