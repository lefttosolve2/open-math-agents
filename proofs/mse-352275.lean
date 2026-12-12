import OMAStatements.S_mse_352275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_352275.main := by
  intro p hp
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hcop : Nat.Coprime p (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff, ZMod.wilsons_lemma, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  · have h1 : (p - 1) ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) le_rfl
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
