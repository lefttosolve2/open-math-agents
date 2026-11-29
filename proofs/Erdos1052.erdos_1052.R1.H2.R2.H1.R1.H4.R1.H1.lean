import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

/-! Seed odd-part divisibility `2 ^ v_2(n) + 1 ∣ n / 2 ^ v_2(n)` for unitary perfect numbers. -/

private lemma isUnitaryPerfect_seed_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    Odd (2 ^ padicValNat 2 n + 1) := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne', hsum]
  have h2dvdn : 2 ∣ n := by
    by_contra h2ndvd
    have h2not : 2 ∉ n.primeFactors := fun h2 => h2ndvd (Nat.dvd_of_mem_primeFactors h2)
    have hne1 : n ≠ 1 := by
      rintro rfl
      simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
    have hcard_pos : 0 < n.primeFactors.card := by
      rw [Finset.card_pos]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩⟩
    by_cases hcard1 : n.primeFactors.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
      rw [hp_eq, Finset.prod_singleton] at hprod hself
      omega
    · have hv2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
          (2 * n).factorization 2 := congrArg (fun x => x.factorization 2) hprod
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
        Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h2ndvd] at hv2
      have hsum_ge : n.primeFactors.card ≤
          ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := fun heq => h2not (heq ▸ hp)
        have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hne2).pow
        have h2d : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
      omega
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h1le : 1 ≤ padicValNat 2 n := by
    rw [← ha]
    exact Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvdn
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    have hev : Even (2 ^ padicValNat 2 n) := (Nat.even_pow' (by omega)).mpr even_two
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdn, hpos.ne'⟩
  have hseed_dvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hprod, ← ha, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← ha]
    exact Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hseed_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact hodd
  exact ⟨h1le, hcop.dvd_of_dvd_mul_left hseed_dvd, hodd⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H1 :=
  fun _ hn => isUnitaryPerfect_seed_facts hn
