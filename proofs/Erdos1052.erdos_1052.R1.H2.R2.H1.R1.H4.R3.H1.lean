import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3
-- Credit: @heftystepon123-bit

namespace Erdos1052TwoAdicAccounting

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

private lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra h2not
  have hprod := prod_eq_two_mul hn
  have hodd : ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩)
  have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod]
    have hconst : 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    rcases hp_prime.eq_two_or_odd with h2 | hodd_p
    · exact absurd h2 hp_ne2
    · have : p ^ n.factorization p % 2 = 1 := by
        rw [Nat.pow_mod, hodd_p, one_pow, Nat.one_mod]
      omega
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 4 ∣ 2 * n :=
      (show 4 ∣ 2 ^ n.primeFactors.card from
        show 2 ^ 2 ∣ 2 ^ n.primeFactors.card from Nat.pow_dvd_pow 2 (by omega)).trans h2pow
    omega
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have hself := Nat.prod_factorization_pow_eq_self hn.2.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using hself.symm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.prod_empty] at hprod hn_eq
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp, Finset.prod_singleton] at hprod hn_eq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    have hp_pos : 0 < n.factorization p :=
      hp_prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p))
    have hge2 : 2 ≤ p ^ n.factorization p :=
      le_trans hp_prime.two_le (Nat.le_self_pow hp_pos.ne' p)
    omega

end Erdos1052TwoAdicAccounting

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Erdos1052TwoAdicAccounting.two_mem_primeFactors hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2mem)
  have hprod := Erdos1052TwoAdicAccounting.prod_eq_two_mul hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hsum : padicValNat 2 n + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at hfac_eq
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac2] at hfac_eq
    rw [← Finset.add_sum_erase _ _ h2mem] at hfac_eq
    have h2term : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro hd
      have : 2 ∣ 1 := (Nat.dvd_add_left h2d).mp hd
      omega
    rw [h2term, zero_add] at hfac_eq
    have hsplit := (Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
      (fun p => n.factorization p ≠ 1) (fun p => (1 + p ^ n.factorization p).factorization 2)).symm
    have hReq : (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) = R := by
      ext p; simp [R]; tauto
    have hSeq : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) = S := by
      ext p; simp [S]; tauto
    rw [hsplit, hReq, hSeq] at hfac_eq
    have hSsum : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ S, (1 + p).factorization 2 :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hSsum] at hfac_eq
    omega
  refine ⟨ha1, hsum, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqm, hqne2, _⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm
    rcases hqp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hqne2
    · have hmod : q ^ n.factorization q % 2 = 1 := by
        rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
  · intro p hp
    obtain ⟨hpm, hpne2, _⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    rcases hpp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hpne2
    · exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
  · intro q hq hq4 hodd
    obtain ⟨k, hk⟩ := hodd
    have hq2 : q ^ 2 % 4 = 1 := by
      rw [sq, Nat.mul_mod, hq4]
    have hqk : q ^ (2 * k) % 4 = 1 := by
      rw [pow_mul, Nat.pow_mod, hq2, one_pow]
      decide
    have hqodd : q ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, Nat.mul_mod, hqk, hq4]
    have h4dvd : 2 ^ 2 ∣ 1 + q ^ n.factorization q := by
      rw [hk]
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
