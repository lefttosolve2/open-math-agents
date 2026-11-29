import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H2_R3.H1 := by
  intro c a S hc ha hS hbal
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hprodS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hprod1S0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hu0 : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h2dvd_b : 2 ∣ 2 ^ a * c := (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp rfl
    exact (hS 2 hp).2 h2dvd_b
  have hfac_rhs : ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    have hc2 : c.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, hk⟩ := hc; omega)
    have hS2 : (∏ p ∈ S, p).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p hp => by
        rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne (Ne.symm (hS_ne2 p hp))]
    rw [Nat.factorization_mul (by positivity) hprodS0, Finsupp.add_apply, hS2, add_zero,
      Nat.factorization_mul two_ne_zero hb0, Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hc2]
    omega
  have hfac_lhs : ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 := by
    have hSprod : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    have h1 := congrArg (fun m => m.factorization 2) hbal
    rw [hfac_rhs, Nat.factorization_mul hu0 hprod1S0, Finsupp.add_apply, hSprod] at h1
    omega
  calc (S.filter (fun p => p % 4 = 3)).card + S.card
      = ∑ p ∈ S, ((if p % 4 = 3 then 1 else 0) + 1) := by
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 := hS_ne2 p hp
        have hodd := (hS p hp).1.odd_of_ne_two hp2
        by_cases hmod : p % 4 = 3
        · have hd4 : 2 ^ 2 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
          have hge2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd4
          simp [hmod]; omega
        · obtain ⟨k, hk⟩ := hodd
          have hd2 : 2 ∣ 1 + p := ⟨k + 1, by omega⟩
          have hge1 := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd2
          simp [hmod]; omega
    _ ≤ a + 1 := hfac_lhs
