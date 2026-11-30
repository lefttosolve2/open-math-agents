import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R2.H2.R2.H2
-- Credit: @emmanuel-atuobi

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H2 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  constructor
  · have hfac2 := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod_apply hnz, Nat.factorization_mul (by norm_num) hn0,
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hfac2
    by_cases h2mem : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase n.primeFactors _ h2mem] at hfac2
      have h2d : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
      have he₂ : 1 ≤ n.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mp h2d
      have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
        rw [hk, pow_succ]
        omega
      have hz2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnot2
      omega
    · rw [Finset.erase_eq_of_notMem h2mem]
      omega
  · intro ℓ hℓ hℓ2
    have hfacℓ := congrArg (fun m : ℕ => m.factorization ℓ) hprod
    rw [Nat.factorization_prod_apply hnz, Nat.factorization_mul (by norm_num) hn0,
      Finsupp.coe_add, Pi.add_apply] at hfacℓ
    have h2ℓ : ¬ ℓ ∣ 2 := fun hd =>
      hℓ2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hℓ.ne_one)
    have hz2ℓ : (2 : ℕ).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd h2ℓ
    set S := n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)
    have hcard : S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization ℓ := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro p hp
      have hmod : p ^ n.factorization p % ℓ = ℓ - 1 := (Finset.mem_filter.mp hp).2
      have hdiv := Nat.div_add_mod (p ^ n.factorization p) ℓ
      have hℓ1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by have := hℓ.two_le; omega)
      have hdvd : ℓ ∣ 1 + p ^ n.factorization p := by
        refine ⟨p ^ n.factorization p / ℓ + 1, ?_⟩
        calc 1 + p ^ n.factorization p
            = 1 + (ℓ * (p ^ n.factorization p / ℓ) + p ^ n.factorization p % ℓ) := by rw [hdiv]
          _ = ℓ * (p ^ n.factorization p / ℓ) + (ℓ - 1 + 1) := by rw [hmod]; ring
          _ = ℓ * (p ^ n.factorization p / ℓ + 1) := by rw [hℓ1]; ring
      exact (Nat.Prime.dvd_iff_one_le_factorization hℓ (by positivity)).mp hdvd
    have hsub : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization ℓ ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
