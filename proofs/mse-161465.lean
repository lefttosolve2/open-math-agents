import OMAStatements.S_mse_161465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_161465.main := by
  intro a b ha hb hab
  have h0 : a ^ Nat.totient b ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self a (Nat.totient_pos.mpr hb).ne')
  have e1 : b ^ Nat.totient a ≡ 1 [MOD a] := Nat.ModEq.pow_totient hab.symm
  have e2 : a ^ Nat.totient b ≡ 1 [MOD b] := Nat.ModEq.pow_totient hab
  have h0' : b ^ Nat.totient a ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self b (Nat.totient_pos.mpr ha).ne')
  have h1 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD a] := by
    have := h0.add e1
    rwa [zero_add] at this
  have h2 : a ^ Nat.totient b + b ^ Nat.totient a ≡ 1 [MOD b] := by
    have := e2.add h0'
    rwa [add_zero] at this
  exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩
