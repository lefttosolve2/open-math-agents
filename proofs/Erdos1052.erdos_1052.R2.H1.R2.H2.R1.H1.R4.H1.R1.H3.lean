import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H3
-- Credit: @soumynona-dev
--
-- Distinct primes are units modulo each other, so Fermat reduces the exponent
-- of q modulo p - 1. Divisibility of 1 + q^e is unchanged by that reduction.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H3 := by
  intro p q e hp hq hne hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  have hunit : (q : ZMod p) ≠ 0 := by
    intro h
    have hdq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq).symm
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hunit
  let r := e % (p - 1)
  let t := e / (p - 1)
  have hsplit : e = (p - 1) * t + r := (Nat.div_add_mod e (p - 1)).symm
  have hpow : (q : ZMod p) ^ e = (q : ZMod p) ^ r := by
    calc
      (q : ZMod p) ^ e = (q : ZMod p) ^ ((p - 1) * t + r) := by rw [hsplit]
      _ = ((q : ZMod p) ^ (p - 1)) ^ t * (q : ZMod p) ^ r := by rw [pow_add, pow_mul]
      _ = (q : ZMod p) ^ r := by rw [hfermat, one_pow, one_mul]
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdiv
  have hred : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
    push_cast at hz
    exact hz
  have hfull : (1 : ZMod p) + (q : ZMod p) ^ e = 0 := by rw [hpow, hred]
  have hcast : ((1 + q ^ e : ℕ) : ZMod p) = 0 := by
    push_cast
    exact hfull
  exact (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mp hcast
