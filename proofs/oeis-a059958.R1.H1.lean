import OMAReductions.R_oeis_a059958_R1

-- Step oeis-a059958.R1.H1: hypothesis H1 of reduction oeis-a059958.R1

/-! RESEARCH ATTEMPT (local). If m(m+1) has at least k distinct prime factors it is at least the product of the first k primes, which rules out all small m except m in 48..64 and 173..208, factored explicitly; since m and m+1 are coprime, the first m reaching n prime factors has exactly n, giving a(n) = base(n) - 1 for n <= 7. -/

namespace OMA.A059958H1
open Finset

theorem prod_nth_le (k : ℕ) : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = k →
    ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ ∏ p ∈ S, p := by
  induction k with
  | zero => intro S _ hc; rw [Finset.card_eq_zero] at hc; subst hc; simp
  | succ k ih =>
    intro S hS hc
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hqS : S.max' hne ∈ S := S.max'_mem hne
    have hqp : (S.max' hne).Prime := hS _ hqS
    have hsub : S ⊆ (range (S.max' hne + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (S.le_max' p hp), hS p hp⟩
    have hcnt : S.card ≤ Nat.count Nat.Prime (S.max' hne + 1) := by
      rw [Nat.count_eq_card_filter_range]; exact Finset.card_le_card hsub
    have hcs : Nat.count Nat.Prime (S.max' hne + 1) = Nat.count Nat.Prime (S.max' hne) + 1 := by
      rw [Nat.count_succ]; simp [hqp]
    have hkq : k ≤ Nat.count Nat.Prime (S.max' hne) := by omega
    have hnth : Nat.nth Nat.Prime k ≤ S.max' hne := by
      calc Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (S.max' hne)) :=
            Nat.nth_monotone Nat.infinite_setOf_prime hkq
        _ = S.max' hne := Nat.nth_count hqp
    have hS'c : (S.erase (S.max' hne)).card = k := by
      rw [Finset.card_erase_of_mem hqS]; omega
    have ih' := ih (S.erase (S.max' hne)) (fun p hp => hS p (Finset.mem_of_mem_erase hp)) hS'c
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase S (fun p => p) hqS, mul_comm]
    exact Nat.mul_le_mul hnth ih'

theorem bound (N k : ℕ) (hN : N ≠ 0) (hk : k ≤ N.primeFactors.card) :
    ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ N := by
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hk
  have h1 := prod_nth_le k t (fun p hp => Nat.prime_of_mem_primeFactors (ht hp)) htc
  have h2 : (∏ p ∈ t, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset t N.primeFactors (fun p => p) ht).trans
      (Nat.prod_primeFactors_dvd N)
  exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h2)

theorem nth_of_count {p i : ℕ} (hp : p.Prime) (h : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← h]; exact Nat.nth_count hp

theorem nthv : Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
    Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
    Nat.nth Nat.Prime 6 = 17 := by
  refine ⟨nth_of_count (by norm_num) (by decide), nth_of_count (by norm_num) (by decide),
    nth_of_count (by norm_num) (by decide), nth_of_count (by norm_num) (by decide),
    nth_of_count (by norm_num) (by decide), nth_of_count (by norm_num) (by decide),
    nth_of_count (by norm_num) (by decide)⟩

theorem small (n m L : ℕ) (hn : 0 < n) (hL : L * (L + 1) < ∏ i ∈ range n, Nat.nth Nat.Prime i)
    (hm : m ≤ L) : (m * (m + 1)).primeFactors.card < n := by
  by_contra h
  push_neg at h
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp at h
    omega
  have hb := bound (m * (m + 1)) n (by positivity) h
  have : m * (m + 1) ≤ L * (L + 1) := Nat.mul_le_mul hm (by omega)
  omega

theorem split (m : ℕ) :
    (m * (m + 1)).primeFactors.card = (m + 1).primeFactors.card + m.primeFactors.card := by
  have hc : Nat.Coprime m (m + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  rw [Nat.Coprime.primeFactors_mul hc,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hc), add_comm]

open OMA.S_oeis_a059958 in
theorem key (n A : ℕ) (hA1 : 1 ≤ A) (hAeq : (A * (A + 1)).primeFactors.card = n)
    (hlt : ∀ m, 1 ≤ m → m < A → (m * (m + 1)).primeFactors.card < n) :
    a n = base n - 1 := by
  have ha : a n = A := by
    unfold a
    apply le_antisymm
    · exact Nat.sInf_le ⟨hA1, hAeq.ge⟩
    · refine le_csInf ⟨A, hA1, hAeq.ge⟩ ?_
      rintro m ⟨h1, h2⟩
      by_contra h
      have := hlt m h1 (by omega)
      omega
  have hmem : 2 ≤ A + 1 ∧
      (A + 1).primeFactors.card + (A + 1 - 1).primeFactors.card = n := by
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel, ← split]; exact hAeq
  have hb : base n = A + 1 := by
    unfold base
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨A + 1, hmem⟩ ?_
      rintro b ⟨h1, h2⟩
      by_contra h
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel, ← split] at h2
      have := hlt m (by omega) (by omega)
      omega
  rw [ha, hb]; rfl

theorem pf (N : ℕ) : N.primeFactors = N.primeFactorsList.toFinset := rfl

end OMA.A059958H1

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn0 hn7
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := OMA.A059958H1.nthv
  interval_cases n
  · refine OMA.A059958H1.key 1 1 le_rfl ?_ (fun m h1 h2 => by omega)
    simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
  · refine OMA.A059958H1.key 2 2 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · exact OMA.A059958H1.small 2 m 1 (by norm_num)
        (by simp [Finset.prod_range_succ, v0, v1]) (by omega)
  · refine OMA.A059958H1.key 3 5 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · exact OMA.A059958H1.small 3 m 4 (by norm_num)
        (by simp [Finset.prod_range_succ, v0, v1, v2]) (by omega)
  · refine OMA.A059958H1.key 4 14 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · exact OMA.A059958H1.small 4 m 13 (by norm_num)
        (by simp [Finset.prod_range_succ, v0, v1, v2, v3]) (by omega)
  · refine OMA.A059958H1.key 5 65 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · by_cases hm : m ≤ 47
      · exact OMA.A059958H1.small 5 m 47 (by norm_num)
          (by simp [Finset.prod_range_succ, v0, v1, v2, v3, v4]) hm
      · interval_cases m <;> simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
  · refine OMA.A059958H1.key 6 209 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · by_cases hm : m ≤ 172
      · exact OMA.A059958H1.small 6 m 172 (by norm_num)
          (by simp [Finset.prod_range_succ, v0, v1, v2, v3, v4, v5]) hm
      · interval_cases m <;> simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
  · refine OMA.A059958H1.key 7 714 (by norm_num) ?_ (fun m h1 h2 => ?_)
    · simp [OMA.A059958H1.pf, Nat.primeFactorsList_ofNat]
    · exact OMA.A059958H1.small 7 m 713 (by norm_num)
        (by simp [Finset.prod_range_succ, v0, v1, v2, v3, v4, v5, v6]) (by omega)
