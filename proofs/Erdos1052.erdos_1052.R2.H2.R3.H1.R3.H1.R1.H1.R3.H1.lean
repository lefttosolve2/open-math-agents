import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3.H1 := by
  rintro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hc
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; rintro ⟨k, hk⟩; omega
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hodd : ∀ p ∈ S, p ≠ 2 ∧ Odd p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hS p hp
    have hne : p ≠ 2 := fun h => hp2 (h ▸ h2b)
    exact ⟨hne, hp1.odd_of_ne_two hne⟩
  have hA : (∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hB : (∏ p ∈ S, (1+p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hPf : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod fun p hp => (hS p hp).1.ne_zero, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (hodd p hp).2.not_two_dvd_nat
  have hR : (2*(2^a*c)*(∏ p ∈ S, p)).factorization 2 = a+1 := by
    rw [Nat.factorization_mul (by positivity) hP]
    rw [Nat.factorization_mul (by positivity) (mul_ne_zero (by positivity) hc0)]
    rw [Nat.factorization_mul (by positivity) hc0]
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hPf,
      Nat.factorization_eq_zero_of_not_dvd h2c,
      Nat.Prime.factorization Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    simp
    omega
  have hkey := congrArg (fun m => m.factorization 2) heq
  rw [Nat.factorization_mul hA hB, Finsupp.add_apply, hR] at hkey
  have hfac : (∏ p ∈ S, (1+p)).factorization 2 = ∑ p ∈ S, (1+p).factorization 2 := by
    rw [Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply]
  have h1 : ∀ p ∈ S, 1 ≤ (1+p).factorization 2 := by
    intro p hp
    obtain ⟨k, hk⟩ := (hodd p hp).2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
  have h2 : ∀ p ∈ S.filter (fun p => p % 4 = 3), 2 ≤ (1+p).factorization 2 := by
    intro p hp
    have hp4 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hs : ∑ p ∈ S, (1+p).factorization 2
      = ∑ p ∈ S.filter (fun p => p % 4 = 3), (1+p).factorization 2
      + ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1+p).factorization 2 :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) _).symm
  have hc2 : (S.filter (fun p => p % 4 = 3)).card + (S.filter (fun p => ¬ p % 4 = 3)).card = S.card := by
    simpa using Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) (fun _ => (1:ℕ))
  have hA1 : 2 * (S.filter (fun p => p % 4 = 3)).card
      ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1+p).factorization 2 := by
    calc 2 * (S.filter (fun p => p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum h2
  have hA2 : (S.filter (fun p => ¬ p % 4 = 3)).card
      ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1+p).factorization 2 := by
    calc (S.filter (fun p => ¬ p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => h1 p (Finset.mem_filter.mp hp).1
  rw [hfac] at hkey
  omega
