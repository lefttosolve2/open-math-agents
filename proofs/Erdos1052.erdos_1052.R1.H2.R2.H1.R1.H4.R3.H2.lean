import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3
-- Credit: @heftystepon123-bit

namespace Erdos1052OrdComplDvd

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hnnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hnnot, hn.1]
    omega
  let f : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p ^ n.factorization p
  have hprod_add : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ T ∈ n.primeFactors.powerset, f T := by
    have h1 := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
    simpa [f] using h1
  have hbij : ∑ T ∈ n.primeFactors.powerset, f T = ∑ d ∈ U, d := by
    refine Finset.sum_bij (fun T _ => f T) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hmul : f T * f (n.primeFactors \ T) = n := by
        dsimp only [f]
        rw [mul_comm, Finset.prod_sdiff hTsub]
        have hself := Nat.prod_factorization_pow_eq_self hn0
        simpa [Finsupp.prod, Nat.support_factorization] using hself
      have hdvd : f T ∣ n := ⟨f (n.primeFactors \ T), hmul.symm⟩
      have hpos : 0 < f T := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
      have hdiv : n / f T = f (n.primeFactors \ T) := by
        conv_lhs => rw [← hmul]
        exact Nat.mul_div_cancel_left _ hpos
      have hcop : (f T).Coprime (n / f T) := by
        rw [hdiv]
        refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
        have hp' := Nat.prime_of_mem_primeFactors (hTsub hp)
        have hq' := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)
        have hne : p ≠ q := fun he => (Finset.mem_sdiff.mp hq).2 (he ▸ hp)
        exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _
      by_cases hfeq : f T = n
      · rw [hfeq]; exact Finset.mem_insert_self n _
      · apply Finset.mem_insert_of_mem
        have hle : f T ≤ n := Nat.le_of_dvd hn.2 hdvd
        simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hpos, lt_of_le_of_ne hle hfeq⟩, hdvd, hcop⟩
    · intro T1 hT1 T2 hT2 heq
      have h1sub : T1 ⊆ n.primeFactors := Finset.mem_powerset.mp hT1
      have h2sub : T2 ⊆ n.primeFactors := Finset.mem_powerset.mp hT2
      ext p
      constructor
      · intro hp1
        have hp_prime := Nat.prime_of_mem_primeFactors (h1sub hp1)
        have hp_pos : 0 < n.factorization p :=
          hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (h1sub hp1))
        have hp_dvd : p ∣ f T1 :=
          (dvd_pow_self p hp_pos.ne').trans (Finset.dvd_prod_of_mem _ hp1)
        rw [heq] at hp_dvd
        obtain ⟨q, hq2, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
        have hq_prime := Nat.prime_of_mem_primeFactors (h2sub hq2)
        have := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
        exact this ▸ hq2
      · intro hp2
        have hp_prime := Nat.prime_of_mem_primeFactors (h2sub hp2)
        have hp_pos : 0 < n.factorization p :=
          hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (h2sub hp2))
        have hp_dvd : p ∣ f T2 :=
          (dvd_pow_self p hp_pos.ne').trans (Finset.dvd_prod_of_mem _ hp2)
        rw [← heq] at hp_dvd
        obtain ⟨q, hq1, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
        have hq_prime := Nat.prime_of_mem_primeFactors (h1sub hq1)
        have := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
        exact this ▸ hq1
    · intro d hd
      have hinfo : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
        rcases Finset.mem_insert.mp hd with hdn | hprop
        · rw [hdn]
          exact ⟨hn.2, dvd_refl n, by rw [Nat.div_self hn.2]; exact Nat.coprime_one_right n⟩
        · simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hprop
          exact ⟨hprop.1.1, hprop.2.1, hprop.2.2⟩
      obtain ⟨hdpos, hddvd, hdcop⟩ := hinfo
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hddvd hn0), ?_⟩
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_ndvd : ¬ p ∣ n / d := fun hdiv =>
          hp_prime.not_dvd_one (hdcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hddvd
        have hnd0 : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
        rw [← hmul, Nat.factorization_mul hdpos.ne' hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
      dsimp only [f]
      rw [Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]]
      have hself := Nat.prod_factorization_pow_eq_self hdpos.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using hself
  rw [hprod_add, hbij, hsumU]

end Erdos1052OrdComplDvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3.H2 := by
  intro n hn
  dsimp only
  intro ha1 hsum hR1 hS1 hR2
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  constructor
  · let R3 := R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
    let Ro := R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q)))
    have hRcard : R3.card + Ro.card = R.card := by
      have h := Finset.sum_filter_add_sum_filter_not R
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q)) (fun _ => 1)
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
    have hRsplit : ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 =
        (∑ q ∈ R3, (1 + q ^ n.factorization q).factorization 2) +
        (∑ q ∈ Ro, (1 + q ^ n.factorization q).factorization 2) :=
      (Finset.sum_filter_add_sum_filter_not R _ _).symm
    have hR3sum : 2 * R3.card ≤ ∑ q ∈ R3, (1 + q ^ n.factorization q).factorization 2 := by
      have h := Finset.sum_le_sum (s := R3) (f := fun _ => 2)
        (g := fun q => (1 + q ^ n.factorization q).factorization 2) fun q hq => by
          obtain ⟨hqR, hq4, hodd⟩ := Finset.mem_filter.mp hq
          exact hR2 q hqR hq4 hodd
      simpa [mul_comm] using h
    have hRosum : Ro.card ≤ ∑ q ∈ Ro, (1 + q ^ n.factorization q).factorization 2 := by
      have h := Finset.sum_le_sum (s := Ro) (f := fun _ => 1)
        (g := fun q => (1 + q ^ n.factorization q).factorization 2) fun q hq =>
          hR1 q (Finset.mem_filter.mp hq).1
      simpa using h
    have hSsum : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      have h := Finset.sum_le_sum (s := S) (f := fun _ => 1)
        (g := fun p => (1 + p).factorization 2) fun p hp => hS1 p hp
      simpa using h
    change R3.card + R.card + S.card ≤ padicValNat 2 n + 1
    omega
  · have hn0 : n ≠ 0 := hn.2.ne'
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2mem : 2 ∈ n.primeFactors := by
      have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
    have hprod := Erdos1052OrdComplDvd.prod_eq_two_mul hn
    have hord_dvd : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 * n := by
      have h1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2
      have h2 : ∏ p ∈ S, (1 + p) = ∏ p ∈ S, (1 + p ^ n.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      have h3 : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣
          ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _)
      rw [hprod] at h3
      exact h1.trans (h2 ▸ h3)
    have hn_split : n = 2 ^ n.factorization 2 *
        ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
      have hself : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [hself, ← Finset.mul_prod_erase _ _ h2mem]
      congr 1
      have hpart := (Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
        (fun p => n.factorization p ≠ 1) (fun p => p ^ n.factorization p)).symm
      have hReq : (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) = R := by
        ext p; simp [R]; tauto
      have hSeq : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) = S := by
        ext p; simp [S]; tauto
      rw [hpart, hReq, hSeq]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) *
        ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
      conv_lhs => rw [hn_split]
      rw [pow_succ']
      ring
    rw [h2n_eq] at hord_dvd
    have hcop : Nat.Coprime (∏ p ∈ S, ordCompl[2] (1 + p)) (2 ^ (n.factorization 2 + 1)) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.prod_left
      intro p _
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).symm
    exact hcop.dvd_of_dvd_mul_left hord_dvd
