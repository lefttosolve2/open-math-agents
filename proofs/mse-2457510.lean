import OMAStatements.S_mse_2457510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2457510.main := by
  intro n hn hodd
  have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).2 hodd
  refine ⟨Nat.totient n, Nat.totient_pos.2 (by omega), Nat.totient_lt n hn, ?_⟩
  have h := Nat.ModEq.pow_totient hc
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).1 h.symm
