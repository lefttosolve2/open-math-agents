import OMAStatements.S_oeis_a372974

-- Problem: A372974: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused positive number such that a(n) is coprime to a(n-1) and omega(a(n)) doe
-- Upstream: formal-conjectures statements/oeis-a372974.lean:0 (declaration OMA.S_oeis_a372974.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Proof outline.
* `b i = a (i + 1)` (0-indexed terms); `terms k = [b 0, ..., b (k+1)]`.
* The candidate set at each step is nonempty (a large prime, or a product of two large primes
  when the previous term is a prime power), so every term is positive, lies in the candidate set
  (hence is new: `b` is injective), consecutive terms are coprime, and the term is `≤` every
  candidate.
* Surjectivity: if `m` never occurs, infinitely many terms `t` are coprime to `m` with
  `ω t ≠ ω m` (otherwise, with five large primes `q₁..q₅`, every late term would be divisible by
  at least three of them, since otherwise one of `r₁`, `r₁r₂`, `r₁r₂r₃` built from the missing
  ones is a smaller eligible unused candidate; then two consecutive terms share a `qᵢ`).
  After such a term `m` is eligible, so the next term is `≤ m`, impossible for late terms.
-/

namespace A372974Proof

open ArithmeticFunction OMA.S_oeis_a372974

theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

theorem terms_prefix (k j : ℕ) : terms k <+: terms (k + j) := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (List.prefix_append _ _)

theorem terms_getD_eq {k K i : ℕ} (hk : k ≤ K) (hi : i < k + 2) :
    (terms k).getD i 0 = (terms K).getD i 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨t, ht⟩ := terms_prefix k j
  rw [← ht, List.getD_append _ _ _ _ (by rw [terms_length]; exact hi)]

/-- 0-indexed terms of the sequence. -/
noncomputable def b (i : ℕ) : ℕ := (terms i).getD i 0

theorem terms_getD_b {k i : ℕ} (hi : i < k + 2) : (terms k).getD i 0 = b i := by
  rcases le_total k i with h | h
  · exact terms_getD_eq h (by omega)
  · exact (terms_getD_eq h (by omega)).symm

theorem terms_eq_map (k : ℕ) : terms k = (List.range (k + 2)).map b := by
  apply List.ext_getElem
  · simp [terms_length]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← terms_getD_b (k := k) (by rw [terms_length] at h1; exact h1)]
    rw [List.getD_eq_getElem _ _ h1]

theorem b_zero : b 0 = 1 := rfl

theorem b_one : b 1 = 2 := by
  simp [b, terms]

theorem b_succ_succ (k : ℕ) : b (k + 2) = next (terms k) := by
  rw [← terms_getD_b (k := k + 1) (by omega)]
  simp only [terms]
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem last_terms (k : ℕ) : (terms k).getLastD 0 = b (k + 1) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, terms_length]
  rw [← terms_getD_b (k := k) (by omega), List.getD_eq_getElem?_getD]
  simp

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ i ≤ k + 1, b i = x := by
  rw [terms_eq_map]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = b (n - 1) := by
  unfold a
  exact terms_getD_b (by omega)

theorem exists_cand (L : List ℕ) (c : ℕ) (hc : 0 < c) :
    ∃ x, 0 < x ∧ x ∉ L ∧ Nat.Coprime c x ∧ cardDistinctFactors x ≠ cardDistinctFactors c := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (L.sum + c + 1)
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hLp : ∀ y ∈ L, y < p := fun y hy => by
    have := List.le_sum_of_mem hy; omega
  have hcop : ∀ r : ℕ, r.Prime → c < r → Nat.Coprime c r := fun r hr hcr =>
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr
      (fun h => absurd (Nat.le_of_dvd hc h) (by omega))))
  by_cases h1 : cardDistinctFactors c = 1
  · refine ⟨p * q, Nat.mul_pos hp.pos hq.pos, ?_, ?_, ?_⟩
    · intro hm
      have := hLp _ hm
      have : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      have : p * 1 < p * q := Nat.mul_lt_mul_of_pos_left (by have := hq.two_le; omega) hp.pos
      omega
    · exact Nat.Coprime.mul_right (hcop p hp (by omega)) (hcop q hq (by omega))
    · rw [cardDistinctFactors_mul ((Nat.coprime_primes hp hq).mpr (by omega)),
        cardDistinctFactors_apply_prime hp, cardDistinctFactors_apply_prime hq, h1]
      omega
  · refine ⟨p, hp.pos, fun hm => absurd (hLp _ hm) (lt_irrefl _), hcop p hp (by omega), ?_⟩
    rw [cardDistinctFactors_apply_prime hp]
    exact fun h => h1 h.symm

/-- the candidate set at step `k` -/
def S (k : ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∉ terms k ∧ Nat.Coprime (b (k + 1)) x ∧
    cardDistinctFactors x ≠ cardDistinctFactors (b (k + 1))}

theorem b_succ_succ' (k : ℕ) : b (k + 2) = sInf (S k) := by
  rw [b_succ_succ, next, last_terms]; rfl

theorem b_spec (k : ℕ) : 0 < b (k + 1) ∧ b (k + 2) ∈ S k := by
  induction k with
  | zero =>
    refine ⟨by rw [b_one]; norm_num, ?_⟩
    rw [b_succ_succ']
    obtain ⟨x, hx⟩ := exists_cand (terms 0) (b 1) (by rw [b_one]; norm_num)
    exact Nat.sInf_mem ⟨x, hx⟩
  | succ k ih =>
    have hpos : 0 < b (k + 1 + 1) := ih.2.1
    refine ⟨hpos, ?_⟩
    rw [b_succ_succ']
    obtain ⟨x, hx⟩ := exists_cand (terms (k + 1)) (b (k + 1 + 1)) hpos
    exact Nat.sInf_mem ⟨x, hx⟩

theorem b_pos (i : ℕ) : 0 < b i := by
  rcases i with _ | i
  · rw [b_zero]; norm_num
  · exact (b_spec i).1

theorem b_cop (k : ℕ) : Nat.Coprime (b (k + 1)) (b (k + 2)) := (b_spec k).2.2.2.1

theorem b_min (k x : ℕ) (hx : 0 < x) (hn : ∀ i ≤ k + 1, b i ≠ x)
    (hc : Nat.Coprime (b (k + 1)) x)
    (hw : cardDistinctFactors x ≠ cardDistinctFactors (b (k + 1))) : b (k + 2) ≤ x := by
  rw [b_succ_succ']
  apply Nat.sInf_le
  refine ⟨hx, ?_, hc, hw⟩
  rw [mem_terms]
  rintro ⟨i, hi, h⟩
  exact hn i hi h

theorem b_inj : Function.Injective b := by
  have key : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij
    rcases j with _ | _ | j
    · omega
    · have : i = 0 := by omega
      subst this; rw [b_zero, b_one]; norm_num
    · intro h
      have := (b_spec j).2.2.1
      apply this
      rw [mem_terms]
      exact ⟨i, by omega, h⟩
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact key i j h' h
  · exact key j i h' h.symm

theorem surj_eventually_large (f : ℕ → ℕ) (hinj : Function.Injective f) :
    ∀ B, ∃ J, ∀ j ≥ J, B < f j := by
  intro B
  have hfin : ({j | f j ≤ B} : Set ℕ).Finite :=
    Set.Finite.preimage (hinj.injOn) (Set.finite_Iic B)
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun j hj => ?_⟩
  by_contra hc
  have : j ≤ M := hM (show f j ≤ B by omega)
  omega

theorem surj_exists_primes (B0 : ℕ) :
    ∃ T : Finset ℕ, T.card = 5 ∧ ∀ p ∈ T, p.Prime ∧ B0 < p := by
  have hinf : ({p | p.Prime ∧ B0 < p} : Set ℕ).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (B0 + M + 1)
    have : p ≤ M := hM ⟨hp2, by omega⟩
    omega
  obtain ⟨T, hT, hc⟩ := hinf.exists_subset_card_eq 5
  exact ⟨T, hc, fun p hp => hT hp⟩

theorem surj_omega_three (r1 r2 r3 : ℕ) (h1 : r1.Prime) (h2 : r2.Prime) (h3 : r3.Prime)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    cardDistinctFactors r1 = 1 ∧ cardDistinctFactors (r1 * r2) = 2 ∧
      cardDistinctFactors (r1 * r2 * r3) = 3 := by
  have c12 : Nat.Coprime r1 r2 := (Nat.coprime_primes h1 h2).2 h12
  have c13 : Nat.Coprime r1 r3 := (Nat.coprime_primes h1 h3).2 h13
  have c23 : Nat.Coprime r2 r3 := (Nat.coprime_primes h2 h3).2 h23
  have e1 := cardDistinctFactors_apply_prime h1
  have e2 := cardDistinctFactors_apply_prime h2
  have e3 := cardDistinctFactors_apply_prime h3
  have f12 : cardDistinctFactors (r1 * r2) = 2 := by
    rw [cardDistinctFactors_mul c12, e1, e2]
  refine ⟨e1, f12, ?_⟩
  rw [cardDistinctFactors_mul (Nat.Coprime.mul_left c13 c23), f12, e3]

theorem surj_inter (T A A' : Finset ℕ) (hA : A ⊆ T) (hA' : A' ⊆ T) (hT : T.card = 5)
    (h3 : 3 ≤ A.card) (h3' : 3 ≤ A'.card) : ∃ q, q ∈ A ∧ q ∈ A' := by
  have hu : (A ∪ A').card ≤ 5 := hT ▸ Finset.card_le_card (Finset.union_subset hA hA')
  have := Finset.card_union_add_card_inter A A'
  have hne : (A ∩ A').Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨q, hq⟩ := hne
  exact ⟨q, (Finset.mem_inter.1 hq).1, (Finset.mem_inter.1 hq).2⟩

/-- Abstract surjectivity for the greedy sequence. -/
theorem surj_of_greedy (f : ℕ → ℕ) (hinj : Function.Injective f)
    (hcop : ∀ k, Nat.Coprime (f (k + 1)) (f (k + 2)))
    (hmin : ∀ k x, 0 < x → (∀ i ≤ k + 1, f i ≠ x) → Nat.Coprime (f (k + 1)) x →
      cardDistinctFactors x ≠ cardDistinctFactors (f (k + 1)) → f (k + 2) ≤ x) :
    ∀ m, 0 < m → ∃ i, f i = m := by
  intro m hm
  by_contra hnot
  push Not at hnot
  have hE := surj_eventually_large f hinj
  -- Claim A
  have claimA : ∀ N, ∃ n ≥ N, Nat.Coprime (f n) m ∧
      cardDistinctFactors (f n) ≠ cardDistinctFactors m := by
    intro N
    by_contra hN
    push Not at hN
    set B0 := m + ∑ j ∈ Finset.range N, f j with hB0
    have hsmall : ∀ j < N, f j ≤ B0 := by
      intro j hj
      have : f j ≤ ∑ j ∈ Finset.range N, f j :=
        Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      omega
    have hnever : ∀ x, B0 < x → Nat.Coprime x m →
        cardDistinctFactors x ≠ cardDistinctFactors m → ∀ i, f i ≠ x := by
      intro x hx hxm hxk i hi
      by_cases hiN : i < N
      · have := hsmall i hiN; omega
      · exact hxk (hi ▸ hN i (by omega) (hi ▸ hxm))
    obtain ⟨T, hTcard, hTp⟩ := surj_exists_primes B0
    set P := ∏ p ∈ T, p with hP
    have hPpos : 0 < P := Finset.prod_pos (fun p hp => (hTp p hp).1.pos)
    obtain ⟨J, hJ⟩ := hE P
    -- generic contradiction
    have hgen : ∀ s, J ≤ s + 2 → ∀ x, B0 < x → x ∣ P → Nat.Coprime (f (s + 1)) x →
        Nat.Coprime x m → cardDistinctFactors x = cardDistinctFactors m ∨
          cardDistinctFactors x = cardDistinctFactors (f (s + 1)) := by
      intro s hs x hx hxP hc hxm
      by_contra hcon
      push Not at hcon
      have hle := hmin s x (by omega) (fun i _ => hnever x hx hxm hcon.1 i) hc hcon.2
      have := hJ (s + 2) hs
      have := Nat.le_of_dvd hPpos hxP
      omega
    have hprimeCop : ∀ q ∈ T, Nat.Coprime q m := by
      intro q hq
      refine (Nat.Prime.coprime_iff_not_dvd (hTp q hq).1).2 (fun hd => ?_)
      have := Nat.le_of_dvd hm hd
      have := (hTp q hq).2
      omega
    have hthree : ∀ s, J ≤ s + 2 → 3 ≤ (T.filter (· ∣ f (s + 1))).card := by
      intro s hs
      by_contra hlt
      have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun q => q ∣ f (s + 1))
      obtain ⟨U, hUsub, hUcard⟩ :=
        Finset.exists_subset_card_eq (s := T.filter (fun q => ¬ q ∣ f (s + 1))) (n := 3)
          (by omega)
      obtain ⟨r1, r2, r3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hUcard
      have mem : ∀ r ∈ ({r1, r2, r3} : Finset ℕ), r ∈ T ∧ ¬ r ∣ f (s + 1) := by
        intro r hr
        exact Finset.mem_filter.1 (hUsub hr)
      obtain ⟨m1, n1⟩ := mem r1 (by simp)
      obtain ⟨m2, n2⟩ := mem r2 (by simp)
      obtain ⟨m3, n3⟩ := mem r3 (by simp)
      obtain ⟨p1, g1⟩ := hTp r1 m1
      obtain ⟨p2, g2⟩ := hTp r2 m2
      obtain ⟨p3, g3⟩ := hTp r3 m3
      have cb1 : Nat.Coprime (f (s + 1)) r1 :=
        ((Nat.Prime.coprime_iff_not_dvd p1).2 n1).symm
      have cb2 : Nat.Coprime (f (s + 1)) r2 :=
        ((Nat.Prime.coprime_iff_not_dvd p2).2 n2).symm
      have cb3 : Nat.Coprime (f (s + 1)) r3 :=
        ((Nat.Prime.coprime_iff_not_dvd p3).2 n3).symm
      have cm1 := hprimeCop r1 m1
      have cm2 := hprimeCop r2 m2
      have cm3 := hprimeCop r3 m3
      have hdvd : r1 * r2 * r3 ∣ P := by
        have : ∏ p ∈ ({r1, r2, r3} : Finset ℕ), p ∣ P :=
          Finset.prod_dvd_prod_of_subset _ _ _ (fun r hr => (mem r hr).1)
        simpa [Finset.prod_insert, h12, h13, h23, mul_assoc] using this
      have hd1 : r1 ∣ P := Dvd.dvd.trans ⟨r2 * r3, by ring⟩ hdvd
      have hd2 : r1 * r2 ∣ P := Dvd.dvd.trans ⟨r3, by ring⟩ hdvd
      obtain ⟨o1, o2, o3⟩ := surj_omega_three r1 r2 r3 p1 p2 p3 h12 h13 h23
      have pos2 : 0 < r2 := p2.pos
      have pos3 : 0 < r3 := p3.pos
      have k1 := hgen s hs r1 g1 hd1 cb1 cm1
      have le2 : r1 ≤ r1 * r2 := Nat.le_mul_of_pos_right r1 pos2
      have le3 : r1 * r2 ≤ r1 * r2 * r3 := Nat.le_mul_of_pos_right (r1 * r2) pos3
      have k2 := hgen s hs (r1 * r2) (by omega) hd2
        (Nat.Coprime.mul_right cb1 cb2) (Nat.Coprime.mul_left cm1 cm2)
      have k3 := hgen s hs (r1 * r2 * r3) (by omega) hdvd
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right cb1 cb2) cb3)
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left cm1 cm2) cm3)
      omega
    obtain ⟨q, hq1, hq2⟩ := surj_inter T _ _ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hTcard (hthree J (by omega)) (hthree (J + 1) (by omega))
    have hqd1 := (Finset.mem_filter.1 hq1).2
    have hqd2 := (Finset.mem_filter.1 hq2).2
    have hp := (hTp q (Finset.mem_filter.1 hq1).1).1
    have hg : q ∣ Nat.gcd (f (J + 1)) (f (J + 1 + 1)) := Nat.dvd_gcd hqd1 hqd2
    rw [hcop J] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
  obtain ⟨J, hJ⟩ := hE m
  obtain ⟨n, hn, hnc, hnk⟩ := claimA (J + 1)
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have hle := hmin s m hm (fun i _ => hnot i) hnc (Ne.symm hnk)
  have := hJ (s + 2) (by omega)
  omega

theorem bij : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [a_eq n hn]; exact b_pos _
  · intro n hn n' hn' h
    simp only [Set.mem_setOf_eq] at hn hn'
    rw [a_eq n hn, a_eq n' hn'] at h
    have := b_inj h
    omega
  · intro m hm
    simp only [Set.mem_setOf_eq] at hm
    obtain ⟨i, hi⟩ := surj_of_greedy b b_inj b_cop b_min m hm
    refine ⟨i + 1, by simp, ?_⟩
    rw [a_eq (i + 1) (by omega)]
    simpa using hi

end A372974Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372974.main := by
  exact A372974Proof.bij
