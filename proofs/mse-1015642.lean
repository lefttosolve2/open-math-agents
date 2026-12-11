import OMAStatements.S_mse_1015642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1015642.main := by
  intro m hm
  refine ⟨Nat.totient m, Nat.totient_pos.mpr hm.pos, ?_⟩
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have h := Nat.ModEq.pow_totient hc
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
