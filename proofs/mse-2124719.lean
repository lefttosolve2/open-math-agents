import OMAStatements.S_mse_2124719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2124719.main := by
  intro n hn h
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : ((Nat.factorial m : ℕ) : ZMod (m + 2)) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have h0 : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self _
  push_cast at h0
  rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ, Nat.cast_mul, h1, mul_one]
  push_cast
  linear_combination h0
