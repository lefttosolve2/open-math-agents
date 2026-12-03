import OMAStatements.S_mse_7049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_7049.main := by
  intro a ha hg
  have h := Nat.ModEq.pow_totient (show Nat.Coprime a 23 from hg)
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23)] at h
  have h2 := h.pow 7
  rw [← pow_mul, one_pow] at h2
  have hpos : 1 ≤ a ^ 154 := Nat.one_le_pow _ _ (by omega)
  exact (Nat.modEq_iff_dvd' hpos).1 h2.symm
