import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H2_R1
import Mathlib

namespace OMAE1052Mod4

theorem mod4_bound : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 := by
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hc
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a0 hc0
  have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hS10 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hL0 : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hfac := congrArg (fun n => n.factorization 2) heq
  rw [Nat.factorization_mul hL0 hS10, Finsupp.add_apply,
      Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hS0, Finsupp.add_apply,
      Nat.factorization_mul two_ne_zero hb0, Finsupp.add_apply,
      Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_prod (fun p _ => (by omega : 1 + p ≠ 0)), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply] at hfac
  have hc2 : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd] at hc)
  have hS2 : ∑ p ∈ S, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp => by
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h).symm
  have hpt : ∀ p ∈ S, 1 + (if p % 4 = 3 then 1 else 0) ≤ (1 + p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    have hodd : p % 2 = 1 := Nat.odd_iff.mp ((hS p hp).1.odd_of_ne_two hp2)
    split_ifs with h4
    · have h4d : (2 : ℕ) ^ 2 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4d
    · have h2d : 2 ∣ 1 + p := ⟨(1 + p) / 2, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at hsum
  omega

end OMAE1052Mod4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H2_R1.H1 :=
  fun c a S hc ha hS heq => by have h := OMAE1052Mod4.mod4_bound c a S hc ha hS heq; omega
