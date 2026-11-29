import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H2 := by
  intro n hn hodd h3n
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  have ha1 : 1 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hnpos.ne'⟩
    exact (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans (hfact2 ▸ Nat.ordProj_dvd n 2)
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hnpos.ne'⟩
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hunion : R ∪ S = n.primeFactors.erase 2 := by
    ext p
    simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hS_pow : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_base : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hbal :
      (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
        2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    have hlhs :
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
          (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) *
            (∏ p ∈ S, (1 + p)) := by
      rw [← Finset.mul_prod_erase _ _ h2mem, ← hunion, Finset.prod_union hdisj, hfact2, hS_pow,
        mul_assoc]
    have hrhs :
        2 * n =
          2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
      conv_lhs => rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hnpos.ne']
      rw [← Finset.mul_prod_erase _ _ h2mem, ← hunion, Finset.prod_union hdisj, hfact2, hS_base]
      rw [pow_succ']
      ring
    rw [← hlhs, hsum, hrhs]
  have hcnt : S.card + R.card ≤ padicValNat 2 n + 1 := by
    have hR2 : 2 ^ R.card ∣ ∏ q ∈ R, (1 + q ^ n.factorization q) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
      have hqmem := (Finset.mem_filter.mp hq).1
      have hqne2 := (Finset.mem_filter.mp hq).2.1
      have hqp := Nat.prime_of_mem_primeFactors hqmem
      have hqodd : Odd q := hqp.odd_of_ne_two hqne2
      obtain ⟨k, hk⟩ := hqodd.pow (n := n.factorization q)
      exact ⟨k + 1, by omega⟩
    have hS2 : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpmem := (Finset.mem_filter.mp hp).1
      have hpne2 := (Finset.mem_filter.mp hp).2.1
      have hpp := Nat.prime_of_mem_primeFactors hpmem
      obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hpne2
      exact ⟨k + 1, by omega⟩
    have hdvd_lhs :
        2 ^ (R.card + S.card) ∣
          (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) *
            (∏ p ∈ S, (1 + p)) := by
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hR2 hS2) _
    rw [hbal, mul_assoc] at hdvd_lhs
    have hcopR : Nat.Coprime (2 ^ (R.card + S.card)) (∏ q ∈ R, q ^ n.factorization q) := by
      refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun q hq => ?_)
      have hqmem := (Finset.mem_filter.mp hq).1
      have hqne2 := (Finset.mem_filter.mp hq).2.1
      have hqp := Nat.prime_of_mem_primeFactors hqmem
      refine Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => ?_)
      exact hqne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd).symm
    have hcopS : Nat.Coprime (2 ^ (R.card + S.card)) (∏ p ∈ S, p) := by
      refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp => ?_)
      have hpmem := (Finset.mem_filter.mp hp).1
      have hpne2 := (Finset.mem_filter.mp hp).2.1
      have hpp := Nat.prime_of_mem_primeFactors hpmem
      refine Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => ?_
      exact hpne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hd).symm
    have hpow_dvd : 2 ^ (R.card + S.card) ∣ 2 ^ (padicValNat 2 n + 1) :=
      (hcopR.mul_right hcopS).dvd_of_dvd_mul_right hdvd_lhs
    have hle : R.card + S.card ≤ padicValNat 2 n + 1 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow_dvd
    omega
  exact ⟨ha1, h3mem, hbal, hcnt⟩
