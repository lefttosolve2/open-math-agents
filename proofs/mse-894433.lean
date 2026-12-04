import OMAStatements.S_mse_894433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_894433.main := by
  intro k l hk hl h
  have h1 : k ^ Nat.totient l ≡ 1 [MOD l] := Nat.ModEq.pow_totient h.symm
  have h2 : l ^ Nat.totient k ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.2 (dvd_pow_self l (Nat.totient_pos.2 hk).ne')
  have h3 : l ^ Nat.totient k ≡ 1 [MOD k] := Nat.ModEq.pow_totient h
  have h4 : k ^ Nat.totient l ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.2 (dvd_pow_self k (Nat.totient_pos.2 hl).ne')
  have hl' := h1.add h2
  have hk' := h4.add h3
  rw [add_zero] at hl'
  rw [zero_add] at hk'
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hl', hk'⟩
