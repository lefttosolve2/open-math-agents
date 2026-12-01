import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro p k q r hp _hodd hk _hne0 hd2 hnd
  have g : r ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have c : (q : ZMod (p ^ k)) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have d : IsUnit (q : ZMod (p ^ k)) :=
    isUnit_iff_exists_inv.mpr ⟨(q : ZMod (p ^ k)) ^ (2 * r - 1), by
      rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega, c]⟩
  have b : Nat.Coprime q (p ^ k) := (ZMod.isUnit_iff_coprime q (p ^ k)).mp d
  have e : Nat.Coprime q p := b.coprime_dvd_right (dvd_pow_self p (by omega))
  have a : (q : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    have f : q ^ Nat.totient (p ^ k) ≡ 1 [MOD p ^ k] := Nat.ModEq.pow_totient b
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr f
  exact ⟨hcop, orderOf_dvd_iff_pow_eq_one.mpr hpow_tot⟩
