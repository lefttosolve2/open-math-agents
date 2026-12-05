import OMAStatements.S_mse_2401756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2401756.main := by
  intro m hm h
  have hcop : Nat.Coprime 2 (2 * m + 1) := by
    rw [Nat.coprime_two_left]
    exact ⟨m, rfl⟩
  have hu : (2 : ZMod (2 * m + 1)) ^ Nat.totient (2 * m + 1) = 1 := by
    have := ZMod.pow_totient (ZMod.unitOfCoprime 2 hcop)
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at this
    exact_mod_cast this
  have hd : orderOf (2 : ZMod (2 * m + 1)) ∣ Nat.totient (2 * m + 1) := orderOf_dvd_of_pow_eq_one hu
  have hlt : Nat.totient (2 * m + 1) < 2 * m + 1 := Nat.totient_lt _ (by omega)
  have hpos : 0 < Nat.totient (2 * m + 1) := Nat.totient_pos.mpr (by omega)
  obtain ⟨c, hc⟩ := hd
  rcases c with _ | _ | c
  · omega
  · simpa using hc.symm
  · nlinarith [Nat.zero_le (orderOf (2 : ZMod (2 * m + 1)) * c)]
