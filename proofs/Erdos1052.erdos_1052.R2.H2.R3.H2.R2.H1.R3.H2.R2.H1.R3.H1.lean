import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H1_R3.H1 := by
  intro c a S hcodd ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hcodd
  have h2notc : ¬ 2 ∣ c := by
    intro h2; obtain ⟨k, rfl⟩ := hcodd; omega
  have h2dvd_b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hSodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hS p hp
    exact hpp.eq_two_or_odd.resolve_left fun h => hnd (h ▸ h2dvd_b)
  have hu_ne : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hS1_ne : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hSp_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hb_ne : 2 * (2 ^ a * c) ≠ 0 := by positivity
  have hv_eq := congrArg (fun m => m.factorization 2) heq
  rw [Nat.factorization_mul hu_ne hS1_ne, Finsupp.add_apply,
      Nat.factorization_mul hb_ne hSp_ne, Finsupp.add_apply] at hv_eq
  have hSp_fac2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact Nat.factorization_eq_zero_of_not_dvd fun h2p => by have := hSodd p hp; omega
  have hb_fac2 : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
    rw [show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by rw [pow_succ', mul_assoc],
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hsum_le : ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 := by
    have hprod_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    omega
  have hge1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hodd := hSodd p hp
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero (by omega))
  exact (Finset.card_eq_sum_ones S).trans_le ((Finset.sum_le_sum hge1).trans hsum_le)
