import OMAStatements.S_mo_222182

namespace OMA.Mo222182

open OMA.S_mo_222182 Filter
open scoped Topology

theorem proper_divisor_le {d n : ℕ} (hd : d ∣ n) (hlt : d < n) :
    d ≤ n / n.minFac := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  exact (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).2
    (calc
      d * n.minFac ≤ d * k := Nat.mul_le_mul_left d
        (Nat.minFac_le_of_dvd hk2 ⟨d, by simpa [mul_comm] using hk⟩)
      _ = n := hk.symm)

theorem candidate_admissible (M N : ℕ) : Admissible M N (candidate M N) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  obtain ⟨haI, haM⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbI, hbM⟩ := Finset.mem_filter.mp hb
  have hda := Nat.gcd_dvd_left a b
  have hdb := Nat.gcd_dvd_right a b
  have hleA := Nat.le_of_dvd (Finset.mem_Icc.mp haI).1 hda
  have hleB := Nat.le_of_dvd (Finset.mem_Icc.mp hbI).1 hdb
  rcases hleA.lt_or_eq with hlt | heq
  · exact (proper_divisor_le hda hlt).trans haM
  · exact (proper_divisor_le hdb (by omega)).trans hbM

-- Divide by the least prime factor only while the resulting divisor exceeds M.
theorem exists_representative (M : ℕ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ d / d.minFac ≤ M ∧ (d ≤ M → d = n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n / n.minFac ≤ M
    · exact ⟨n, hn, dvd_refl _, h, fun _ => rfl⟩
    · let e := n / n.minFac
      have he : M < e := Nat.lt_of_not_ge h
      have he_dvd : e ∣ n := ⟨n.minFac, by
        rw [mul_comm]
        exact (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩
      have hn1 : n ≠ 1 := by
        intro h1
        subst n
        simp [Nat.minFac_one] at h
        omega
      have he_lt : e < n := Nat.div_lt_self hn (Nat.minFac_prime hn1).one_lt
      obtain ⟨d, hd, hdvd, hdm, hdsmall⟩ := ih e he_lt (by omega)
      exact ⟨d, hd, hdvd.trans he_dvd, hdm, fun hle => by
        have := hdsmall hle
        omega⟩

theorem extremum (M N : ℕ) (hM : 0 < M) :
    IsGreatest {k : ℕ | ∃ A : Finset ℕ, Admissible M N A ∧ A.card = k} (extremal M N) := by
  refine ⟨⟨candidate M N, candidate_admissible M N, rfl⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  classical
  have hex (a : ℕ) (ha : a ∈ A) :=
    exists_representative M hM a (Finset.mem_Icc.mp (hA.1 ha)).1
  choose! f hf using hex
  unfold extremal
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    obtain ⟨hd, hdvd, hdm, _⟩ := hf a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hd, (Nat.le_of_dvd (Finset.mem_Icc.mp (hA.1 ha)).1 hdvd).trans
        (Finset.mem_Icc.mp (hA.1 ha)).2⟩, hdm⟩
  · intro a ha b hb hab
    obtain ⟨_, hda, _, haeq⟩ := hf a ha
    obtain ⟨_, hdb, _, hbeq⟩ := hf b hb
    change f a = f b at hab
    rw [← hab] at hdb hbeq
    by_contra hne
    have hg := hA.2 ha hb hne
    have hle := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (Finset.mem_Icc.mp (hA.1 ha)).1)
      (Nat.dvd_gcd hda hdb)).trans hg
    exact hne ((haeq hle).symm.trans (hbeq hle))

theorem prime_sum_unbounded (B : ℝ) : ∃ K : ℕ, B < ∑ p ∈ Nat.primesLE K, (1 : ℝ) / p := by
  by_contra h
  push Not at h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := B)
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · intro n
    cases n with
    | zero =>
      simpa [Nat.primesLE_zero] using h 0
    | succ K =>
      simpa only [Nat.primesLE_eq_filter_range, Finset.sum_filter, Set.indicator,
        Set.mem_ofPred_eq, Nat.succ_eq_add_one] using h K

theorem small_totient_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ((primorial K).totient : ℝ) / primorial K < ε := by
  obtain ⟨B, hB⟩ := eventually_atTop.1
    ((tendsto_order.1 Real.tendsto_exp_neg_atTop_nhds_zero).2 ε hε)
  obtain ⟨K, hK⟩ := prime_sum_unbounded B
  refine ⟨K, ?_⟩
  let q := primorial K
  have hq : (0 : ℝ) < q := by exact_mod_cast primorial_pos K
  have heuler := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at heuler
  change (q.totient : ℝ) / q < ε
  rw [heuler, mul_div_cancel_left₀ _ hq.ne', primeFactors_primorial]
  calc
    ∏ p ∈ Nat.primesLE K, (1 - (p : ℝ)⁻¹)
        ≤ ∏ p ∈ Nat.primesLE K, Real.exp (-(1 / (p : ℝ))) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
          · have hp' : (1 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
            exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
          · simpa [one_div, sub_eq_add_neg, add_comm] using
              Real.add_one_le_exp (-(1 / (p : ℝ)))
    _ = Real.exp (-(∑ p ∈ Nat.primesLE K, (1 : ℝ) / p)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := hB _ hK.le

-- A member above K * M has no prime factor at most K.
theorem cardinal_upper (K M N : ℕ) :
    extremal M N ≤ K * M + (primorial K).totient * (N / primorial K + 1) := by
  let q := primorial K
  let small := Finset.Icc 1 (K * M)
  let coprime := (Finset.Ico 1 (1 + N)).filter (fun n => q.Coprime n)
  have hsub : candidate M N ⊆ small ∪ coprime := by
    intro n hn
    obtain ⟨hnI, hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnN⟩ := Finset.mem_Icc.mp hnI
    by_cases hnsmall : n ≤ K * M
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hnpos, hnsmall⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hnpos, by omega⟩, ?_⟩)
      by_contra hc
      obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpK : p ≤ K := by
        apply Nat.le_of_mem_primesLE
        rw [← primeFactors_primorial]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpq, primorial_ne_zero K⟩
      have hmin := Nat.minFac_le_of_dvd hp.two_le hpn
      apply hnsmall
      calc
        n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        _ ≤ K * M := Nat.mul_le_mul (hmin.trans hpK) hdiv
  calc
    extremal M N ≤ (small ∪ coprime).card := Finset.card_le_card hsub
    _ ≤ small.card + coprime.card := Finset.card_union_le _ _
    _ ≤ K * M + q.totient * (N / q + 1) := by
      have hs : small.card = K * M := by simp [small, Nat.card_Icc]
      rw [hs]
      exact Nat.add_le_add_left (Nat.Ico_filter_coprime_le 1 N (primorial_ne_zero K)) _

theorem density (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (extremal (M N) N : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun N => ha.trans_le (by positivity)), ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := small_totient_ratio hε
  let q := primorial K
  have hq : (0 : ℝ) < q := by exact_mod_cast primorial_pos K
  have hlim : Tendsto
      (fun N : ℕ => (K : ℝ) * ((M N : ℝ) / N) + (q.totient : ℝ) / N + (q.totient : ℝ) / q)
      atTop (𝓝 ((q.totient : ℝ) / q)) := by
    simpa only [mul_zero, zero_add] using
      ((hM.const_mul (K : ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat (q.totient : ℝ))).add_const
        ((q.totient : ℝ) / q)
  filter_upwards [(tendsto_order.1 hlim).2 ε hK, eventually_ge_atTop (1 : ℕ)] with N hNlim hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply lt_of_le_of_lt _ hNlim
  have hcard := cardinal_upper K (M N) N
  change extremal (M N) N ≤ K * M N + q.totient * (N / q + 1) at hcard
  have hcardR : (extremal (M N) N : ℝ) ≤ (K : ℝ) * M N +
      (q.totient : ℝ) * ((↑(N / q) : ℝ) + 1) := by exact_mod_cast hcard
  have hdiv : (↑(N / q) : ℝ) ≤ (N : ℝ) / q := by
    apply (le_div_iff₀ hq).2
    exact_mod_cast Nat.div_mul_le_self N q
  calc
    (extremal (M N) N : ℝ) / N ≤
        ((K : ℝ) * M N + (q.totient : ℝ) * ((N : ℝ) / q + 1)) / N := by
      exact div_le_div_of_nonneg_right (hcardR.trans (by gcongr)) hNpos.le
    _ = (K : ℝ) * ((M N : ℝ) / N) + (q.totient : ℝ) / N + (q.totient : ℝ) / q := by
      field_simp
      ring

end OMA.Mo222182

theorem OMA.solution : type_of% @OMA.S_mo_222182.main := by
  exact ⟨OMA.Mo222182.extremum, OMA.Mo222182.density⟩
