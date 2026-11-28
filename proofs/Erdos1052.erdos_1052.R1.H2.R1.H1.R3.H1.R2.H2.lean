import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H2

Apply Fermat's little theorem in `ZMod z` to get `2 * d = orderOf (2 : ZMod z) ∣ z - 1`, hence
`2 * d + 1 ≤ z`, and use `Odd (a / d)` with `d ∣ a` to equate `d.factorization 2 = a.factorization 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H1R3H1R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro a z ha1 hz hz2
  dsimp only
  set d := orderOf (2 : ZMod z) / 2
  intro hd0 hord_ev hda hqodd
  let : Fact z.Prime := ⟨hz⟩
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h
    have hzd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzd).resolve_left hz.ne_one)
  have hflt : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hord_dvd : orderOf (2 : ZMod z) ∣ z - 1 := orderOf_dvd_of_pow_eq_one hflt
  have h2d_eq : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨k, hk⟩ := hord_ev
    dsimp [d]
    omega
  have h2d_dvd : 2 * d ∣ z - 1 := h2d_eq ▸ hord_dvd
  have hz3 : 3 ≤ z := by have := hz.two_le; omega
  have h2d_le : 2 * d ≤ z - 1 := Nat.le_of_dvd (by omega) h2d_dvd
  have hq_pos : 0 < a / d := by obtain ⟨t, ht⟩ := hqodd; omega
  have hq_not2 : ¬ 2 ∣ a / d := by obtain ⟨t, ht⟩ := hqodd; omega
  have hq_fac2 : (a / d).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not2
  have hmul : d * (a / d) = a := Nat.mul_div_cancel' hda
  have hfac : d.factorization 2 = a.factorization 2 := by
    rw [← hmul, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hq_fac2, add_zero]
  exact ⟨h2d_dvd, by omega, hfac⟩

end ProofR1H2R1H1R3H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H2 :=
  ProofR1H2R1H1R3H1R2H2.h2
