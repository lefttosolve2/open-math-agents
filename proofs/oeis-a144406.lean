import OMAStatements.S_oeis_a144406

namespace OMA.P_oeis_a144406

open OMA.S_oeis_a144406

/-!
## Proof of L. Edson Jeffery's OEIS A144406 Conjecture

1. `boundedComps n k` consists precisely of all lists `l : List ℕ` with `(∀ x ∈ l, 1 ≤ x ∧ x ≤ n)`
   and `l.sum = k`.
2. Hence for `k ≤ n`, `boundedComps (n + 1) k = boundedComps n k`.
3. For `1 ≤ n` and `j ≤ n`, `boundedComps (n + 1) (n + 1 + j) \ boundedComps n (n + 1 + j)`
   consists of compositions of `n + 1 + j` containing at least one part equal to `n + 1`.
   Since `2 * (n + 1) > n + 1 + j`, every such composition contains **exactly one** part equal
   to `n + 1`, so splitting at that unique occurrence gives an explicit bijection with pairs
   `(l₁, l₂)` of arbitrary compositions whose sums satisfy `l₁.sum + l₂.sum = j`.
4. Splitting at every occurrence of `1` in all compositions of `j + 1` establishes the exact
   same bijection between `Σ l ∈ boundedComps (j + 1) (j + 1), {i : Fin l.length // l[i] = 1}`
   and pairs `(l₁, l₂)` of compositions with `l₁.sum + l₂.sum = j`, proving that
   `a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j` directly
   without even needing the closed form!
-/

private lemma mem_boundedComps (n : ℕ) :
    ∀ k : ℕ, ∀ l : List ℕ,
      l ∈ boundedComps n k ↔ (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) ∧ l.sum = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l
    cases k with
    | zero =>
      unfold boundedComps
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons x xs =>
          have hx := (hpos x (by simp)).1
          simp only [List.sum_cons] at hsum
          omega
    | succ k' =>
      unfold boundedComps
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨p, ⟨hp1, hpm⟩, hl⟩
        rw [dif_pos hp1, Finset.mem_image] at hl
        rcases hl with ⟨t, ht, rfl⟩
        have hpn : p ≤ n := le_trans hpm (min_le_left _ _)
        have hpk : p ≤ k' + 1 := le_trans hpm (min_le_right _ _)
        have ht' := (ih (k' + 1 - p) (by omega) t).mp ht
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨hp1, hpn⟩
          · exact ht'.1 x hx
        · simp only [List.sum_cons, ht'.2]
          omega
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons p t =>
          have hp := hpos p (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨p, ⟨hp.1, le_min hp.2 (by omega)⟩, ?_⟩
          rw [dif_pos hp.1, Finset.mem_image]
          refine ⟨t, ?_, rfl⟩
          rw [ih (k' + 1 - p) (by omega) t]
          refine ⟨fun x hx => hpos x (List.mem_cons_of_mem p hx), by omega⟩

private lemma boundedComps_eq_of_le {n k : ℕ} (hk : k ≤ n) :
    boundedComps (n + 1) k = boundedComps n k := by
  ext l
  rw [mem_boundedComps, mem_boundedComps]
  constructor
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun x hx => ⟨(hpos x hx).1, ?_⟩, hsum⟩
    have hxle : x ≤ l.sum := List.le_sum_of_mem hx
    omega
  · rintro ⟨hpos, hsum⟩
    exact ⟨fun x hx => ⟨(hpos x hx).1, le_trans (hpos x hx).2 (Nat.le_succ n)⟩, hsum⟩

private lemma boundedComps_mono {n m k : ℕ} (hnm : n ≤ m) :
    boundedComps n k ⊆ boundedComps m k := by
  intro l hl
  rw [mem_boundedComps] at hl ⊢
  exact ⟨fun x hx => ⟨(hl.1 x hx).1, le_trans (hl.1 x hx).2 hnm⟩, hl.2⟩

/-- Pairs of compositions `(l₁, l₂)` with `l₁.sum + l₂.sum = j`. -/
private def splitPairs (j : ℕ) : Finset (List ℕ × List ℕ) :=
  (Finset.range (j + 1)).biUnion fun a =>
    (boundedComps a a ×ˢ boundedComps (j - a) (j - a))

private lemma mem_splitPairs {j : ℕ} {p : List ℕ × List ℕ} :
    p ∈ splitPairs j ↔
      (∀ x ∈ p.1, 1 ≤ x) ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1.sum + p.2.sum = j := by
  unfold splitPairs
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, mem_boundedComps]
  constructor
  · rintro ⟨a, ha, ⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
    exact ⟨fun x hx => (h1 x hx).1, fun x hx => (h2 x hx).1, by omega⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨p.1.sum, by omega, ⟨?_, rfl⟩, ⟨?_, by omega⟩⟩
    · intro x hx
      exact ⟨h1 x hx, List.le_sum_of_mem hx⟩
    · intro x hx
      have hle : x ≤ p.2.sum := List.le_sum_of_mem hx
      exact ⟨h2 x hx, by omega⟩

private lemma card_diff_eq_card_splitPairs {n j : ℕ} (hj : j ≤ n) :
    (boundedComps (n + 1) (n + 1 + j) \ boundedComps n (n + 1 + j)).card =
      (splitPairs j).card := by
  let D := boundedComps (n + 1) (n + 1 + j) \ boundedComps n (n + 1 + j)
  have hmem_D : ∀ l : List ℕ, l ∈ D ↔
      (∀ x ∈ l, 1 ≤ x ∧ x ≤ n + 1) ∧ l.sum = n + 1 + j ∧ (n + 1) ∈ l := by
    intro l
    simp only [D, Finset.mem_sdiff, mem_boundedComps]
    constructor
    · rintro ⟨⟨h1, hsum⟩, hnot⟩
      refine ⟨h1, hsum, ?_⟩
      by_contra hnin
      apply hnot
      refine ⟨fun x hx => ⟨(h1 x hx).1, ?_⟩, hsum⟩
      have hne : x ≠ n + 1 := fun h => hnin (h ▸ hx)
      have hle := (h1 x hx).2
      omega
    · rintro ⟨h1, hsum, hmem⟩
      refine ⟨⟨h1, hsum⟩, fun ⟨h2, _⟩ => ?_⟩
      have := (h2 (n + 1) hmem).2
      omega
  -- Map `(l₁, l₂) ↦ l₁ ++ (n + 1) :: l₂` from `splitPairs j` to `D`
  refine (Finset.card_bij (fun (p : List ℕ × List ℕ) _ => p.1 ++ (n + 1) :: p.2) ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_splitPairs] at hp
    rw [hmem_D]
    refine ⟨?_, ?_, by simp⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h1 | rfl | h2
      · have hle : x ≤ p.1.sum := List.le_sum_of_mem h1
        exact ⟨hp.1 x h1, by omega⟩
      · omega
      · have hle : x ≤ p.2.sum := List.le_sum_of_mem h2
        exact ⟨hp.2.1 x h2, by omega⟩
    · simp only [List.sum_append, List.sum_cons]
      omega
  · intro p1 hp1 p2 hp2 hEq
    rw [mem_splitPairs] at hp1 hp2
    have hnot1 : (n + 1) ∉ p1.1 := fun h => by
      have := List.le_sum_of_mem h; omega
    have hnot2 : (n + 1) ∉ p2.1 := fun h => by
      have := List.le_sum_of_mem h; omega
    -- If `l₁ ++ a :: r₁ = l₂ ++ a :: r₂` and `a ∉ l₁, a ∉ l₂`, then `l₁ = l₂` and `r₁ = r₂`
    have hsplit : ∀ {a : ℕ} {l₁ r₁ l₂ r₂ : List ℕ},
        a ∉ l₁ → a ∉ l₂ → l₁ ++ a :: r₁ = l₂ ++ a :: r₂ → l₁ = l₂ ∧ r₁ = r₂ := by
      intro a l₁
      induction l₁ with
      | nil =>
        intro r₁ l₂ r₂ _ hn2 heq
        cases l₂ with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.2⟩
        | cons y ys =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact absurd (heq.1 ▸ List.mem_cons_self) hn2
      | cons x xs ih =>
        intro r₁ l₂ r₂ hn1 hn2 heq
        cases l₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact absurd (heq.1.symm ▸ List.mem_cons_self) hn1
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have ⟨hxs, hr⟩ := ih (fun h => hn1 (List.mem_cons_of_mem x h))
            (fun h => hn2 (List.mem_cons_of_mem y h)) heq.2
          exact ⟨by rw [heq.1, hxs], hr⟩
    have ⟨h1, h2⟩ := hsplit hnot1 hnot2 hEq
    exact Prod.ext h1 h2
  · intro l hl
    rw [hmem_D] at hl
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hl.2.2
    refine ⟨(l₁, l₂), ?_, rfl⟩
    rw [mem_splitPairs]
    dsimp only
    have hsum : l₁.sum + (n + 1) + l₂.sum = n + 1 + j := by
      have := hl.2.1
      simp only [List.sum_append, List.sum_cons] at this
      omega
    refine ⟨fun x hx => (hl.1 x (by simp [hx])).1,
      fun x hx => (hl.1 x (by simp [hx])).1, by omega⟩

private lemma count_one_eq_card_splits (l : List ℕ) :
    l.count 1 =
      ((Finset.range l.length).filter fun i => l.getD i 0 = 1).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih, List.length_cons]
    have hrange : Finset.range (xs.length + 1) =
        insert 0 ((Finset.range xs.length).image (· + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases k with
      | zero => simp
      | succ k' => simp
    rw [hrange, Finset.filter_insert]
    have hnotmem : 0 ∉ ((Finset.range xs.length).image (· + 1)).filter
        (fun i => (x :: xs).getD i 0 = 1) := by
      simp
    have himg : (((Finset.range xs.length).image (· + 1)).filter
        (fun i => (x :: xs).getD i 0 = 1)).card =
        ((Finset.range xs.length).filter (fun i => xs.getD i 0 = 1)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      congr 1
    simp only [List.getD_cons_zero]
    by_cases hx : x = 1
    · rw [if_pos hx, Finset.card_insert_of_notMem hnotmem, himg, hx]; simp
    · rw [if_neg hx, himg, beq_eq_false_iff_ne.mpr hx]; simp

private lemma a045623_eq_card_splitPairs (j : ℕ) :
    a045623 j = (splitPairs j).card := by
  unfold a045623
  simp_rw [count_one_eq_card_splits]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun (q : Σ l : List ℕ, ℕ) _ => (q.1.take q.2, q.1.drop (q.2 + 1))) ?_ ?_ ?_
  · rintro ⟨l, i⟩ hq
    simp only [Finset.mem_sigma, mem_boundedComps, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨⟨hpos, hsum⟩, hi, hget⟩
    have hsplit : l = l.take i ++ 1 :: l.drop (i + 1) := by
      have h1 := List.take_append_drop i l
      have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
      have h3 : l[i] = 1 := by
        rwa [List.getD_eq_getElem _ _ hi] at hget
      rw [h2, h3] at h1
      exact h1.symm
    rw [mem_splitPairs]
    dsimp only
    refine ⟨fun x hx => (hpos x (hsplit.symm ▸ by simp [hx])).1,
      fun x hx => (hpos x (hsplit.symm ▸ by simp [hx])).1, ?_⟩
    have hs := congrArg List.sum hsplit
    simp only [List.sum_append, List.sum_cons, hsum] at hs
    omega
  · rintro ⟨l1, i1⟩ hq1 ⟨l2, i2⟩ hq2 hEq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq1 hq2
    rcases hq1 with ⟨_, hi1, hget1⟩
    rcases hq2 with ⟨_, hi2, hget2⟩
    have h1 : l1 = l1.take i1 ++ 1 :: l1.drop (i1 + 1) := by
      have ha := List.take_append_drop i1 l1
      have hb : l1.drop i1 = l1[i1] :: l1.drop (i1 + 1) := List.drop_eq_getElem_cons hi1
      have hc : l1[i1] = 1 := by rwa [List.getD_eq_getElem _ _ hi1] at hget1
      rw [hb, hc] at ha; exact ha.symm
    have h2 : l2 = l2.take i2 ++ 1 :: l2.drop (i2 + 1) := by
      have ha := List.take_append_drop i2 l2
      have hb : l2.drop i2 = l2[i2] :: l2.drop (i2 + 1) := List.drop_eq_getElem_cons hi2
      have hc : l2[i2] = 1 := by rwa [List.getD_eq_getElem _ _ hi2] at hget2
      rw [hb, hc] at ha; exact ha.symm
    have htake : l1.take i1 = l2.take i2 := (Prod.mk.inj hEq).1
    have hdrop : l1.drop (i1 + 1) = l2.drop (i2 + 1) := (Prod.mk.inj hEq).2
    have hl : l1 = l2 := by rw [h1, h2, htake, hdrop]
    have hi : i1 = i2 := by
      have hlen := congrArg List.length htake
      rw [List.length_take_of_le (le_of_lt hi1), List.length_take_of_le (le_of_lt hi2)] at hlen
      exact hlen
    subst hl; subst hi; rfl
  · rintro ⟨l₁, l₂⟩ hp
    rw [mem_splitPairs] at hp
    dsimp only at hp
    refine ⟨⟨l₁ ++ 1 :: l₂, l₁.length⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_boundedComps, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with h1 | rfl | h2
        · have := List.le_sum_of_mem h1; exact ⟨hp.1 x h1, by omega⟩
        · omega
        · have := List.le_sum_of_mem h2; exact ⟨hp.2.1 x h2, by omega⟩
      · simp only [List.sum_append, List.sum_cons]; omega
      · simp
      · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
        simp
    · ext1
      · simp
      · simp

private lemma main_proof : type_of% @OMA.S_oeis_a144406.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k _ hk
    unfold a144406Array
    rw [boundedComps_eq_of_le hk]
  · intro j n _ hj
    unfold a144406Array
    have hsub : boundedComps n (n + 1 + j) ⊆ boundedComps (n + 1) (n + 1 + j) :=
      boundedComps_mono (Nat.le_succ n)
    rw [← Finset.card_sdiff_of_subset hsub, card_diff_eq_card_splitPairs hj,
      a045623_eq_card_splitPairs]
  · intro j
    refine tendsto_atTop_of_eventually_const (i₀ := max 1 j) fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 j) hn
    have hnj : j ≤ n := le_trans (le_max_right 1 j) hn
    have hsub : boundedComps n (n + 1 + j) ⊆ boundedComps (n + 1) (n + 1 + j) :=
      boundedComps_mono (Nat.le_succ n)
    have hle : a144406Array n (n + 1 + j) ≤ a144406Array (n + 1) (n + 1 + j) :=
      Finset.card_le_card hsub
    have hdiff : a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j := by
      unfold a144406Array
      rw [← Finset.card_sdiff_of_subset hsub, card_diff_eq_card_splitPairs hnj,
        a045623_eq_card_splitPairs]
    omega

end OMA.P_oeis_a144406

theorem OMA.solution : type_of% @OMA.S_oeis_a144406.main :=
  OMA.P_oeis_a144406.main_proof
