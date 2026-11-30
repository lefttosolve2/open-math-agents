import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W67P_Erdos1052_R2H2R3H2R3H2R2H2R3H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3.H1 := by
  intro c a S hc ha hS hbal
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a0 hc0
  have hu0 : ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hS10 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h2dvd_b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := fun p hp h2 => (hS p hp).2 (h2 ▸ h2dvd_b)
  have hfac := congrArg (fun m => m.factorization 2) hbal
  have hS1_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hS_fac : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun p hp => by
      rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne (hS_ne2 p hp).symm]
  have hb_v2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  rw [Nat.factorization_mul hu0 hS10, Finsupp.add_apply, hS1_fac,
      Nat.factorization_mul (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hb0) hS0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hb0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hb_v2, hS_fac, add_zero] at hfac
  omega

end W67P_Erdos1052_R2H2R3H2R3H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3.H1 :=
  W67P_Erdos1052_R2H2R3H2R3H2R2H2R3H1.sol
