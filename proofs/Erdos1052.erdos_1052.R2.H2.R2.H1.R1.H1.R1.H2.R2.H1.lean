import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R2
import Mathlib

namespace OMAE1052TwoAOne

theorem dvd_odd_part : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  intro c a S hc ha _ heq
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hc
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a0 hc0
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd
          (by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd] at hc), add_zero]
  have hd1 : 2 ^ a + 1 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    conv_lhs => rw [add_comm, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
  have hd2 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hmul : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ']; ring
    rw [← hmul, ← heq]
    exact dvd_mul_of_dvd_left hd1 _
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    omega
  exact hcop.dvd_of_dvd_mul_left hd2

end OMAE1052TwoAOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R2.H1 :=
  OMAE1052TwoAOne.dvd_odd_part
