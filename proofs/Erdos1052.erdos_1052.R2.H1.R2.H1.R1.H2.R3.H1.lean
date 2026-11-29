import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib.NumberTheory.Fermat
import Mathlib.FieldTheory.Finite.Basic

/-! The order obstruction and the exponent reduction follow separately from
an odd prime dividing a power plus one. -/

namespace OMA.CommonOddPrimeExponent

theorem dyadic_dvd {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + q ^ e) : 2 ^ (padicValNat 2 e + 1) ∣ p - 1 := by
  obtain ⟨t, ht⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 e ∣ e)
  have hpow : p ∣ (q ^ t) ^ (2 ^ padicValNat 2 e) + 1 := by
    rw [← pow_mul, mul_comm t, ← ht]
    simpa [add_comm] using hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hpow
  exact ⟨k, by rw [hk, Nat.add_sub_cancel, mul_comm]⟩

theorem mod_exponent_dvd {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + q ^ e) : p ∣ 1 + q ^ (e % (p - 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : e ≠ 0 := by
    rintro rfl
    have hd2 : p ∣ 2 := by simpa using hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  have hz : (1 : ZMod p) + (q : ZMod p) ^ e = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hd
  have hnz : (q : ZMod p) ≠ 0 := by
    intro h
    simp [h, zero_pow he] at hz
  have hpow : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p - 1)) := calc
    _ = (q : ZMod p) ^ (e % (p - 1) + (p - 1) * (e / (p - 1))) :=
      congrArg (fun k : ℕ => (q : ZMod p) ^ k) (Nat.mod_add_div e (p - 1)).symm
    _ = _ := by rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hnz, one_pow, mul_one]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [← hpow]
  exact hz

end OMA.CommonOddPrimeExponent

open OMA.CommonOddPrimeExponent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H1 := by
  intro p q r e f hp hp2 hq hr
  refine ⟨?_, mod_exponent_dvd hp hp2 hq, mod_exponent_dvd hp hp2 hr⟩
  rcases le_total (padicValNat 2 e) (padicValNat 2 f) with h | h
  · rw [max_eq_right h]
    exact dyadic_dvd hp hp2 hr
  · rw [max_eq_left h]
    exact dyadic_dvd hp hp2 hq
