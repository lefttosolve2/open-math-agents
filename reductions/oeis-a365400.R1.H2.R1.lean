import OMAReductions.R_oeis_a365400_R1

/-
A saturated nonprime tail criterion for A365400.
Positions in S are zero-based. The last chosen prime p and omitted primes q
are actual numbers, with a sentinel p = 0 if no prime has been chosen.
Credit: @billylubanski
-/

open OMA.S_oeis_a365400 Finset

namespace OMA.R_oeis_a365400_R1_H2_R1

def H1 : Prop := phiLNDS 40001 = Nat.primeCounting 40001 + 64

-- Tails that cross the seed. Only a finite table of initial scores is needed.
def H2 : Prop :=
  ∀ p n : ℕ, (p = 0 ∨ p.Prime) → p ≤ 40001 → 40001 < n →
    ∀ T : Finset ℕ, T ⊆ Ico p n → n-1 ∈ T → phiNondec T →
    (∀ i ∈ T, ¬ (i+1).Prime ∧ p-1 ≤ Nat.totient (i+1)) →
    (∀ q : ℕ, p < q → q ≤ n → q.Prime →
      ∃ i ∈ T, q ≤ i ∧ Nat.totient (i+1) < q-1) →
    phiLNDS p + T.card ≤ Nat.primeCounting n + 64

-- Late tails must cost at least one omitted prime per selected nonprime.
def H3 : Prop :=
  ∀ p n : ℕ, p.Prime → 40001 < p → p < n →
    ∀ T : Finset ℕ, T ⊆ Ico p n → n-1 ∈ T → phiNondec T →
    (∀ i ∈ T, ¬ (i+1).Prime ∧ p-1 ≤ Nat.totient (i+1)) →
    (∀ q : ℕ, p < q → q ≤ n → q.Prime →
      ∃ i ∈ T, q ≤ i ∧ Nat.totient (i+1) < q-1) →
    Nat.primeCounting p + T.card ≤ Nat.primeCounting n

lemma witness (n : ℕ) :
    ∃ s ⊆ range n, phiNondec s ∧ s.card = phiLNDS n := by
  classical
  unfold phiLNDS
  have hm := Finset.max'_mem
    (image (fun s : Finset ℕ => s.card) ((range n).powerset.filter phiNondec))
    (Finset.image_nonempty.mpr
      ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by intro i j hi; cases hi⟩⟩)
  obtain ⟨s, hs, he⟩ := mem_image.mp hm
  exact ⟨s, mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2, he⟩

lemma bound {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) (hd : phiNondec s) :
    s.card ≤ phiLNDS n := by
  classical
  unfold phiLNDS
  exact Finset.le_max' _ _ (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr hs, hd⟩, rfl⟩)

lemma insert_prime {s : Finset ℕ} (hd : phiNondec s) {j : ℕ} (hj : (j+1).Prime)
    (h : ∀ i ∈ s, j < i → j ≤ Nat.totient (i+1)) : phiNondec (insert j s) := by
  intro x y hx hy hxy
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with he | hy
  · omega
  · simpa only [Nat.totient_prime hj, Nat.add_sub_cancel] using h y hy hxy
  · subst y
    rw [Nat.totient_prime hj, Nat.add_sub_cancel]
    exact (Nat.totient_le _).trans hxy
  · exact hd _ _ hx hy hxy

lemma obstructed {n q : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) (hd : phiNondec s)
    (he : s.card = phiLNDS n) (hq : q.Prime) (hqn : q ≤ n) (hqout : q-1 ∉ s) :
    ∃ i ∈ s, q ≤ i ∧ Nat.totient (i+1) < q-1 := by
  by_contra! h
  have hq1 : q-1+1 = q := Nat.sub_add_cancel hq.one_le
  have hd' := insert_prime hd (j := q-1) (by rwa [hq1]) (fun i hi hlt => h i hi (by omega))
  have hsub : insert (q-1) s ⊆ range n := insert_subset (mem_range.mpr (by omega)) hs
  have hb := bound hsub hd'
  rw [card_insert_of_notMem hqout, he] at hb
  omega

lemma last_prime {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range (n+1)) (hn : ¬ (n+1).Prime) :
    ∃ p ≤ n, (p = 0 ∨ p.Prime ∧ p-1 ∈ s) ∧
      ∀ i ∈ s, p ≤ i → ¬ (i+1).Prime := by
  let t := s.filter fun i => (i+1).Prime
  by_cases ht : t.Nonempty
  · let j := t.max' ht
    have hj := mem_filter.mp (show j ∈ t from max'_mem _ _)
    have hjn := mem_range.mp (hs hj.1)
    have hne : j ≠ n := by intro he; exact hn (he ▸ hj.2)
    refine ⟨j+1, by omega, Or.inr ⟨hj.2, by simpa using hj.1⟩, ?_⟩
    intro i hi hji hpi
    have : i ≤ j := le_max' t i (mem_filter.mpr ⟨hi, hpi⟩)
    omega
  · exact ⟨0, Nat.zero_le _, Or.inl rfl, fun i hi _ hpi =>
      ht ⟨i, mem_filter.mpr ⟨hi, hpi⟩⟩⟩

lemma growth (n : ℕ) :
    phiLNDS n + (if (n+1).Prime then 1 else 0) ≤ phiLNDS (n+1) := by
  obtain ⟨s, hs, hd, he⟩ := witness n
  have hs' : s ⊆ range (n+1) := hs.trans (range_mono (by omega))
  split_ifs with hp
  · have hni : n ∉ s := fun h => (lt_irrefl n) (mem_range.mp (hs h))
    have ha := insert_prime hd hp (fun i hi h => by have := mem_range.mp (hs hi); omega)
    have hb := bound (insert_subset (mem_range.mpr (lt_add_one n)) hs') ha
    rwa [card_insert_of_notMem hni, he] at hb
  · simpa [he] using bound hs' hd

lemma upper_tail (hcross : H2) (hlate : H3) {n : ℕ} (hn : 40001 ≤ n)
    (ih : ∀ p ≤ n, 40001 ≤ p → phiLNDS p = Nat.primeCounting p + 64)
    {s : Finset ℕ} (hs : s ⊆ range (n+1)) (hd : phiNondec s)
    (he : s.card = phiLNDS (n+1)) (hmem : n ∈ s) (hnp : ¬ (n+1).Prime) :
    s.card ≤ Nat.primeCounting (n+1) + 64 := by
  obtain ⟨p, hpn, hp, hnone⟩ := last_prime hs hnp
  let T := s.filter fun i => ¬ i < p
  let A := s.filter fun i => i < p
  have hsplit : A.card + T.card = s.card := card_filter_add_card_filter_not _
  have ha : A.card ≤ phiLNDS p := by
    apply bound
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    · exact fun i j hi hj => hd i j (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have ht : T ⊆ Ico p (n+1) := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt hi', mem_range.mp (hs hi)⟩
  have hend : (n+1)-1 ∈ T := by
    simpa only [Nat.add_sub_cancel] using
      (show n ∈ T from mem_filter.mpr ⟨hmem, not_lt_of_ge hpn⟩)
  have htd : phiNondec T :=
    fun i j hi hj => hd i j (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have hgood : ∀ i ∈ T, ¬ (i+1).Prime ∧ p-1 ≤ Nat.totient (i+1) := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    refine ⟨hnone i hi (by omega), ?_⟩
    rcases hp with rfl | ⟨hprime, hpmem⟩
    · simp
    have hpos := hprime.pos
    have h := hd (p-1) i hpmem hi (by omega)
    rwa [Nat.sub_add_cancel hprime.one_le, Nat.totient_prime hprime] at h
  have hblock : ∀ q : ℕ, p < q → q ≤ n+1 → q.Prime →
      ∃ i ∈ T, q ≤ i ∧ Nat.totient (i+1) < q-1 := by
    intro q hpq hqn hq
    have hmiss : q-1 ∉ s := by
      intro hqmem
      apply hnone (q-1) hqmem (by omega)
      rwa [Nat.sub_add_cancel hq.one_le]
    obtain ⟨i, hi, hqi, hi'⟩ := obstructed hs hd he hq hqn hmiss
    exact ⟨i, mem_filter.mpr ⟨hi, by omega⟩, hqi, hi'⟩
  rcases le_or_gt p 40001 with hp' | hp'
  · have h := hcross p (n+1) (hp.imp_right And.left) hp' (by omega)
      T ht hend htd hgood hblock
    omega
  · have h := hlate p (n+1) (hp.resolve_left (by omega)).1 hp' (by omega)
      T ht hend htd hgood hblock
    have hpval := ih p hpn hp'.le
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a365400_R1.H2 := by
  intro hseed hcross hlate n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases heq : n = 40001
    · subst n
      exact hseed
    obtain _ | n := n
    · omega
    have hprev := ih n (by omega) (by omega)
    have hpi : Nat.primeCounting (n+1) =
        Nat.primeCounting n + if (n+1).Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime (n+1)
    apply le_antisymm
    · obtain ⟨s, hs, hd, he⟩ := witness (n+1)
      have hsub : s.erase n ⊆ range n := by
        intro i hi
        obtain ⟨hne, hi⟩ := mem_erase.mp hi
        have h := mem_range.mp (hs hi)
        exact mem_range.mpr (by omega)
      have hb := bound hsub
        (show phiNondec (s.erase n) from fun i j hi hj =>
          hd i j (mem_erase.mp hi).2 (mem_erase.mp hj).2)
      by_cases hmem : n ∈ s
      · by_cases hpr : (n+1).Prime
        · rw [card_erase_of_mem hmem] at hb
          rw [if_pos hpr] at hpi
          omega
        · rw [← he]
          exact upper_tail hcross hlate (by omega)
            (fun p hp hp' => ih p (by omega) (by omega)) hs hd he hmem hpr
      · rw [erase_eq_of_notMem hmem] at hb
        omega
    · have hg := growth n
      omega

end OMA.R_oeis_a365400_R1_H2_R1
