import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2

/-!
# Step `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1.R1.H1.R2.H2`
-/

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R2.H2 := by
  intro c a S hcodd ha hS heq
  have hc_mod : c % 2 = 1 := Nat.odd_iff.mp hcodd
  have hc0 : c ≠ 0 := by omega
  have h2pow0 : (2 ^ a : ℕ) ≠ 0 := by positivity
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2pow0 hc0
  set u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hSp1_0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hSp_0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hc_not2 : ¬ 2 ∣ c := by omega
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hc_not2
  have hS2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      apply (hS 2 hp).2
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    have hnot : ¬ 2 ∣ p := fun hd =>
      hp2 (((Nat.dvd_prime (hS p hp).1).mp hd).resolve_left (by norm_num)).symm
    exact Nat.factorization_eq_zero_of_not_dvd hnot
  have hSp1_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  have hlhs : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu0 hSp1_0, Finsupp.coe_add, Pi.add_apply, hSp1_fac]
  have hrhs : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hSp_0, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_mul (by norm_num) hb0, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_mul h2pow0 hc0, Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one, hc2, hS2]
    omega
  have hfac := congrArg (fun m : ℕ => m.factorization 2) heq
  change (u * ∏ p ∈ S, (1 + p)).factorization 2 =
    ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 at hfac
  rw [hlhs, hrhs] at hfac
  have hbound : ∑ p ∈ S, (1 + if p % 8 = 7 then 2 else 0) ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    apply Finset.sum_le_sum
    intro p hp
    have hprime : p.Prime := (hS p hp).1
    have hp2 : p ≠ 2 := by
      rintro rfl
      apply (hS 2 hp).2
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    have hnot2 : ¬ 2 ∣ p := fun hd =>
      hp2 (((Nat.dvd_prime hprime).mp hd).resolve_left (by norm_num)).symm
    by_cases h7 : p % 8 = 7
    · simp only [h7, ↓reduceIte]
      have hd8 : 2 ^ 3 ∣ 1 + p := by omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp hd8
    · simp only [h7, ↓reduceIte, add_zero]
      have hd2 : 2 ∣ 1 + p := by omega
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp hd2
  have hsum_eq : ∑ p ∈ S, (1 + if p % 8 = 7 then 2 else 0) =
      S.card + 2 * (S.filter (fun p => p % 8 = 7)).card := by
    have hfilt : ∑ p ∈ S, (if p % 8 = 7 then 2 else 0) =
        2 * (S.filter (fun p => p % 8 = 7)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hfilt]
  omega
