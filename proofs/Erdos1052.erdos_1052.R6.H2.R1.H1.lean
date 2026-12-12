import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H1 := by
  intro n hn h3dvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
      have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
          insert n (Erdos1052.properUnitaryDivisors n) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hdn, _⟩, hc⟩
          rcases eq_or_lt_of_le (Nat.le_of_dvd hn.2 hdn) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hdn hn.2, hlt⟩, hdn, hc⟩
        · rintro (rfl | ⟨_, hdn, hc⟩)
          · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn.2]⟩
          · exact ⟨⟨hdn, hn0⟩, hc⟩
      rw [hsplit, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), hn.1]; omega
    rw [← h1, show ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, p ^ n.factorization p by
      simpa [add_comm] using Finset.prod_add (fun p => p ^ n.factorization p) (fun _ => 1) n.primeFactors]
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      have hs' := Finset.mem_powerset.1 hs
      have hsplit : (∏ p ∈ s, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs']
        exact Nat.prod_factorization_pow_eq_self hn0
      have hdiv : n / ∏ p ∈ s, p ^ n.factorization p = ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs' hp)).pos _)
          (Nat.mul_comm _ _ ▸ hsplit.symm)
      exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨⟨_, hsplit.symm⟩, hn0⟩, hdiv ▸
        Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs' hp))
            (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1)).2
            fun h => (Finset.mem_sdiff.1 hq).2 (h ▸ hp)).pow _ _⟩
    · intro s1 hs1 s2 hs2 heq
      have hsub {a b : Finset ℕ} (ha : a ⊆ n.primeFactors) (hb : b ⊆ n.primeFactors)
          (he : ∏ q ∈ a, q ^ n.factorization q = ∏ q ∈ b, q ^ n.factorization q) : a ⊆ b := fun p hp => by
        have hpP := Nat.prime_of_mem_primeFactors (ha hp)
        have hpd : p ∣ ∏ q ∈ b, q ^ n.factorization q := he ▸ (dvd_pow_self p (by
          have := (hpP.dvd_iff_one_le_factorization hn0).1 (Nat.dvd_of_mem_primeFactors (ha hp)); omega)).trans
          (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqb, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).1 hpd
        rwa [(Nat.prime_dvd_prime_iff_eq hpP (Nat.prime_of_mem_primeFactors (hb hqb))).1 (hpP.dvd_of_dvd_pow hpq)]
      exact Finset.Subset.antisymm (hsub (Finset.mem_powerset.1 hs1) (Finset.mem_powerset.1 hs2) heq)
        (hsub (Finset.mem_powerset.1 hs2) (Finset.mem_powerset.1 hs1) heq.symm)
    · intro d hd
      obtain ⟨hdv, hcop⟩ := Finset.mem_filter.1 hd
      obtain ⟨hdn, _⟩ := Nat.mem_divisors.1 hdv
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdn hn.2).ne'
      refine ⟨d.primeFactors, Finset.mem_powerset.2 (Nat.primeFactors_mono hdn hn0), ?_⟩
      have : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := Nat.prod_factorization_pow_eq_self hd0
      conv_rhs => rw [← this]
      refine Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) ?_
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
      have hpnd : ¬ p ∣ n / d := fun h =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      simpa [Nat.factorization_mul hd0 hnd0, Nat.factorization_eq_zero_of_not_dvd hpnd] using
        (congrArg (·.factorization p) hmul).symm
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have h2fac := congrArg (·.factorization 2) hprod
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero,
      Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply] at h2fac
    have hcard : n.primeFactors.card ≤ 1 := by
      calc n.primeFactors.card = ∑ _ ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 2 :=
          Finset.sum_le_sum fun q hq => (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).1 <| by
            obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two fun h =>
              hodd (h ▸ Nat.dvd_of_mem_primeFactors hq)).pow (n := n.factorization q)
            omega
        _ = 1 := h2fac
    have hpf : n.primeFactors = {3} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.2 (Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3dvd, hn0⟩)) (by simpa using hcard)).symm
    have hns : 3 ^ n.factorization 3 = n := by
      have : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := Nat.prod_factorization_pow_eq_self hn0
      rwa [hpf, Finset.prod_singleton] at this
    rw [hpf, Finset.prod_singleton, hns] at hprod; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have hb1 : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).1 h3dvd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2dvd, hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.2 ⟨by decide, Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3dvd, hn0⟩⟩
  have hval3 : n.factorization 3 = (1 + 2 ^ padicValNat 2 n).factorization 3 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 := by
    have hfac := congrArg (·.factorization 3) hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h2mem, ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ h3mem] at hfac
    have h3b : (1 + 3 ^ n.factorization 3).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd <| by
      have := dvd_pow_self 3 (by omega : n.factorization 3 ≠ 0); omega
    simp [Nat.factorization_mul, Nat.factorization_prod, Finset.prod_ne_zero_iff, hn0,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), h3b, ← ha_eq] at hfac
    exact hfac.symm
  refine ⟨one_le_padicValNat_of_dvd hn0 h2dvd, hb1, hval3, ?_⟩
  let S := ((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 3 := Finset.sum_le_sum fun p hp => by
        obtain ⟨_, hp3, k, hk⟩ := Finset.mem_filter.1 hp
        have hpow3 : p ^ n.factorization p % 3 = 2 := by
          rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, hp3]; norm_num
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1 (by omega)
    _ ≤ ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ n.factorization 3 := by omega
