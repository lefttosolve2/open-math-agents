import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H2 := by
  intro n hn h3dvd ha1 _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
      have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
          insert n (Erdos1052.properUnitaryDivisors n) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
        refine ⟨fun ⟨⟨hd, _⟩, hc⟩ => (eq_or_lt_of_le (Nat.le_of_dvd hn.2 hd)).imp id fun hlt =>
          ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, hlt⟩, hd, hc⟩, ?_⟩
        rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
        · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn.2]⟩
        · exact ⟨⟨hd, hn0⟩, hc⟩
      rw [hsplit, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), hn.1]; omega
    rw [← h1, Finset.prod_one_add]
    refine Finset.sum_nbij' (fun s => ∏ p ∈ s, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      have hs' := Finset.mem_powerset.mp hs
      have hsp : (∏ p ∈ s, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs']
        exact Nat.prod_factorization_pow_eq_self hn0
      have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs' hp)).pos _
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, hsp.symm⟩, hn0⟩, ?_⟩
      rw [Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hsp.symm)]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs' hp))
          (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)).mpr
          fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)).pow _ _
    · exact fun d hd => Finset.mem_powerset.mpr
        (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn0)
    · intro s hs
      have hs' := Finset.mem_powerset.mp hs
      ext q
      rw [← Nat.support_factorization, Finsupp.mem_support_iff,
        Nat.factorization_prod fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs' hp)).ne_zero,
        Finsupp.finsetSum_apply,
        Finset.sum_congr rfl fun p hp => by
          rw [(Nat.prime_of_mem_primeFactors (hs' hp)).factorization_pow, Finsupp.single_apply],
        Finset.sum_ite_eq']
      split_ifs with hq
      · have := ((Nat.prime_of_mem_primeFactors (hs' hq)).dvd_iff_one_le_factorization hn0).mp
          (Nat.dvd_of_mem_primeFactors (hs' hq))
        simp [hq]; omega
      · simp [hq]
    · intro d hd
      obtain ⟨hdv, hcop⟩ := Finset.mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdv).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdn hn.2).ne'
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
      refine Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) ?_
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
      have hfac := congrArg (fun m => m.factorization p) hmul
      rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at hfac
      exact hfac.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩⟩
  have hval2 : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem,
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_prod (fun _ _ => by positivity),
      Finsupp.finsetSum_apply] at hfac
    have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by have := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0); omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hfac; omega
  have hwt : (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 := by
    let O := n.primeFactors.erase 2
    let M := O.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
    have hsum_le : ∑ p ∈ O, (if p ∈ M then 2 else 1) ≤
        ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpOdd := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two (Finset.ne_of_mem_erase hp)
      split_ifs with hM
      · obtain ⟨_, hp4, k, hk⟩ := Finset.mem_filter.mp hM
        have hpow4 : p ^ n.factorization p % 4 = 3 := by
          rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, hp4]; simp
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by omega : 2 ^ 2 ∣ _)
      · obtain ⟨k, hk⟩ := hpOdd.pow (n := n.factorization p)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    have hsum_ite : ∑ p ∈ O, (if p ∈ M then 2 else 1) = O.card + M.card := by
      have hMO : O ∩ M = M := Finset.inter_eq_right.mpr (Finset.filter_subset _ O)
      have hdiff : (O \ M).card + M.card = O.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ O)
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
        Finset.filter_notMem_eq_sdiff, hMO]
      omega
    exact hsum_ite.symm.le.trans (hsum_le.trans hval2.symm.le)
  have hrat : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have hfull : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
      have hterm : ∀ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
          ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := fun p hp => by
        have : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
        push_cast; field_simp; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib,
        show (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * n by exact_mod_cast hprod,
        show (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n by exact_mod_cast Nat.prod_factorization_pow_eq_self hn0]
      have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0; field_simp
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem,
      ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ h3mem] at hfull
    rwa [ha_eq, mul_assoc]
  exact ⟨hval2, hwt, hrat⟩
