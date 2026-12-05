import OMAStatements.S_mse_1784555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1784555.main := by
  intro p a hp hpa
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hpa (h ▸ dvd_zero p))
  have hco : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpa
  refine ⟨Nat.totient a, Nat.totient_pos.mpr ha, ?_⟩
  have h := Nat.ModEq.pow_totient hco
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp h.symm
