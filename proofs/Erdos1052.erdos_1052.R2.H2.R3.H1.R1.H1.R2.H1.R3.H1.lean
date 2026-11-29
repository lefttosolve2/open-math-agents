import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1.R3.H1

Credit: @DPS0340
-/

namespace W22P_Erdos1052_R2H2R3H1R1H1R2H1R3H1

open scoped BigOperators

private lemma sq_not_dvd_rhs (a c : ℕ) (S : Finset ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (p : ℕ) (hpS : p ∈ S) :
    ¬ p * p ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
  have hp := (hS p hpS).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hsplit : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q :=
    (Finset.mul_prod_erase S (fun q => q) hpS).symm
  rw [hsplit]
  intro h
  have h1 : p * p ∣ p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) := by
    rw [show p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) =
      2 * (2 ^ a * c) * (p * ∏ q ∈ S.erase p, q) by ring]
    exact h
  have h' : p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
  rcases hp.dvd_mul.mp h' with h2b | hrest
  · rcases hp.dvd_mul.mp h2b with h2 | hb
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact (hS p hpS).2 hb
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrest
    have hqS := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp hpq).symm

private lemma sigma_two_mul_odd (a c : ℕ) (ha : 0 < a) (hc : Odd c) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc_pos : 0 < c := hc.pos
  have hnot2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have h2_not_c : 2 ∉ c.primeFactors := fun h => hnot2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hpd, -⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right
        have hcop : Nat.Coprime p (2 ^ a) :=
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right a
        exact ⟨hp, hcop.dvd_of_dvd_mul_left hpd, hc_pos.ne'⟩
    · rintro (rfl | ⟨hp, hpd, -⟩)
      · exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c, Nat.mul_ne_zero (by positivity) hc_pos.ne'⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hpd (2 ^ a), Nat.mul_ne_zero (by positivity) hc_pos.ne'⟩
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot2c]
    ring
  have hfac_q : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2_not_c (h ▸ hq)
    rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) Nat.prime_two).mp h))]
    ring
  rw [hpf, Finset.prod_insert h2_not_c, hfac2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl fun q hq => by rw [hfac_q q hq]

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3.H1 := by
  intro a c S b u ha hc hS hbal p hpS hseed
  dsimp only [b, u] at hbal
  have hu := sigma_two_mul_odd a c ha hc
  have key : ¬ p * p ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    rw [← hu, hbal]
    exact sq_not_dvd_rhs a c S ha hS p hpS
  refine ⟨fun h => key (dvd_mul_of_dvd_left (mul_dvd_mul hseed h) _), fun y hyS h => ?_⟩
  have hyprod : 1 + y ∣ ∏ q ∈ S, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hyS
  apply key
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hseed (h.trans hyprod)) _

end W22P_Erdos1052_R2H2R3H1R1H1R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3.H1 :=
  W22P_Erdos1052_R2H2R3H1R1H1R2H1R3H1.sol
