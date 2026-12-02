import OMAStatements.S_mo_221963
/- References:
user76479, On sets of coprime numbers, 2015, https://mathoverflow.net/questions/221963/on-sets-of-coprime-numbers
-/

open Finset OMA.S_mo_221963

private theorem card_containing {α : Type*} [DecidableEq α] (B U : Finset α)
    (hUB : U ⊆ B) (j : ℕ) :
    ((B.powersetCard j).filter fun A => U ⊆ A).card =
      if U.card ≤ j then (B.card - U.card).choose (j - U.card) else 0 := by
  by_cases h : U.card ≤ j
  · rw [if_pos h, ← card_sdiff_of_subset hUB, ← card_powersetCard]
    refine card_nbij' (fun A => A \ U) (fun A => U ∪ A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAcard, hUA⟩ := mem_filter.mp hA
      obtain ⟨hAB, hcard⟩ := mem_powersetCard.mp hAcard
      exact mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff hAB (Subset.refl U), by rw [card_sdiff_of_subset hUA, hcard]⟩
    · intro A hA
      obtain ⟨hAB, hcard⟩ := mem_powersetCard.mp hA
      have hdisjoint : Disjoint U A := disjoint_of_subset_right hAB disjoint_sdiff
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_left⟩
      · exact union_subset hUB (hAB.trans sdiff_subset)
      · rw [card_union_of_disjoint hdisjoint, hcard]
        omega
    · intro A hA
      exact (union_comm _ _).trans (sdiff_union_of_subset (mem_filter.mp hA).2)
    · intro A hA
      exact union_sdiff_cancel_left
        (disjoint_of_subset_right (mem_powersetCard.mp hA).1 disjoint_sdiff)
  · rw [if_neg h, card_eq_zero, filter_eq_empty_iff]
    intro A hA hUA
    exact h ((card_le_card hUA).trans_eq (mem_powersetCard.mp hA).2)

private theorem alternating_powerset {α : Type*} [DecidableEq α] (D : Finset α) :
    (∑ e ∈ D.powerset, (-1 : ℤ) ^ e.card) = if D = ∅ then 1 else 0 := by
  have h := (prod_add (fun _ : α => (-1 : ℤ)) (fun _ => (1 : ℤ)) D).symm
  simp only [prod_const_one, mul_one, neg_add_cancel, prod_const] at h
  rw [h]
  by_cases hD : D = ∅
  · simp [hD]
  · simp [hD, card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hD)]

/-- Reorder the inclusion–exclusion sum by the family being counted. -/
private theorem count_avoiding {α : Type*} [DecidableEq α] (B : Finset α)
    (E : Finset (Finset α)) (hE : ∀ e ∈ E, e ⊆ B) (j : ℕ) :
    (∑ e ∈ E.powerset,
      let t := (e.biUnion id).card
      if t ≤ j then (-1 : ℤ) ^ e.card * ((B.card - t).choose (j - t) : ℤ) else 0) =
      (((B.powersetCard j).filter fun A => (E.filter fun e => e ⊆ A) = ∅).card : ℤ) := by
  classical
  calc
    _ = ∑ e ∈ E.powerset, ∑ A ∈ (B.powersetCard j).filter (fun A => e.biUnion id ⊆ A),
        (-1 : ℤ) ^ e.card := by
      apply sum_congr rfl
      intro e he
      have hU : e.biUnion id ⊆ B :=
        biUnion_subset.mpr fun x hx => hE x (mem_powerset.mp he hx)
      rw [sum_const, nsmul_eq_mul, card_containing B _ hU]
      by_cases h : (e.biUnion id).card ≤ j <;> simp [h, mul_comm]
    _ = ∑ A ∈ B.powersetCard j, ∑ e ∈ (E.filter fun x => x ⊆ A).powerset,
        (-1 : ℤ) ^ e.card := by
      apply sum_comm'
      intro e A
      simp only [mem_filter, mem_powerset, biUnion_subset, id_eq]
      constructor
      · rintro ⟨he, hA, h⟩
        exact ⟨fun x hx => mem_filter.mpr ⟨he hx, h x hx⟩, hA⟩
      · rintro ⟨he, hA⟩
        exact ⟨fun x hx => (mem_filter.mp (he hx)).1, hA, fun x hx => (mem_filter.mp (he hx)).2⟩
    _ = _ := by
      simp_rw [alternating_powerset]
      exact sum_boole _ _

private theorem avoids_conflicts (c n d : ℕ) (A : Finset (Finset ℕ))
    (hA : A ⊆ blocks c n) :
    ((conflicts c n d).filter fun e => e ⊆ A) = ∅ ↔
      (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d) := by
  classical
  rw [filter_eq_empty_iff]
  constructor
  · intro h s hs t ht hst
    by_contra! hgt
    let e : Finset (Finset ℕ) := {s, t}
    have heA : e ⊆ A := by
      intro x hx
      simp only [e, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs
      · exact ht
    have he : e ∈ conflicts c n d := by
      apply mem_filter.mpr
      exact ⟨mem_powersetCard.mpr ⟨heA.trans hA, card_eq_two.mpr ⟨s, t, hst, rfl⟩⟩,
        ⟨s, by simp [e], t, by simp [e], hst, hgt⟩⟩
    exact h he heA
  · intro h e he heA
    obtain ⟨s, hs, t, ht, hst, hgt⟩ := (mem_filter.mp he).2
    exact (not_lt_of_ge (h (heA hs) (heA ht) hst)) hgt

private theorem coefficient_eq_count (c n d j : ℕ) :
    coefficient c n d j = ((((blocks c n).powersetCard j).filter
      fun A : Finset (Finset ℕ) => (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d)).card : ℤ) := by
  classical
  unfold coefficient
  rw [count_avoiding (blocks c n) (conflicts c n d)
    (fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).1)]
  congr 2
  exact filter_congr fun A hA => avoids_conflicts c n d A (mem_powersetCard.mp hA).1

private theorem le_extremum_iff (c n d j : ℕ) :
    j ≤ extremum c n d ↔ ∃ A ∈ (blocks c n).powersetCard j,
      (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d) := by
  classical
  let F := (blocks c n).powerset.filter fun A : Finset (Finset ℕ) =>
    (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d)
  change j ≤ F.sup Finset.card ↔ _
  constructor
  · intro hj
    have hF : F.Nonempty := ⟨∅, by simp [F, Set.Pairwise]⟩
    obtain ⟨T, hT, hmax⟩ := exists_mem_eq_sup F hF Finset.card
    obtain ⟨hTB, hTpair⟩ := mem_filter.mp hT
    obtain ⟨A, hAT, hcard⟩ := exists_subset_card_eq (hmax ▸ hj)
    exact ⟨A, mem_powersetCard.mpr ⟨hAT.trans (mem_powerset.mp hTB), hcard⟩,
      Set.Pairwise.mono (show (A : Set (Finset ℕ)) ⊆ T from hAT) hTpair⟩
  · rintro ⟨A, hA, hpair⟩
    obtain ⟨hAB, hcard⟩ := mem_powersetCard.mp hA
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hAB, hpair⟩)

private theorem coefficient_pos_iff (c n d j : ℕ) :
    0 < coefficient c n d j ↔ j ≤ extremum c n d := by
  rw [coefficient_eq_count, Int.natCast_pos, card_pos, filter_nonempty_iff, le_extremum_iff]

private theorem extremum_le_blocks (c n d : ℕ) :
    extremum c n d ≤ (blocks c n).card := by
  unfold extremum
  apply Finset.sup_le_iff.mpr
  intro A hA
  exact card_le_card (mem_powerset.mp (mem_filter.mp hA).1)

/-- Overlaps cannot exceed the size of a block. -/
private theorem extremum_le_of_min (c n : ℕ) {d e : ℕ} (h : min d c ≤ e) :
    extremum c n d ≤ extremum c n e := by
  classical
  unfold extremum
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hAB, hpair⟩ := mem_filter.mp hA
  apply Finset.le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨hAB, ?_⟩
  intro s hs t ht hst
  have hsB : s ∈ blocks c n := mem_powerset.mp hAB hs
  have hsc : s.card = c := (mem_powersetCard.mp (mem_filter.mp hsB).1).2
  have hc : (s ∩ t).card ≤ c := (card_le_card inter_subset_left).trans_eq hsc
  exact (le_min (hpair hs ht hst) hc).trans h

theorem OMA.solution : type_of% @OMA.S_mo_221963.main := by
  classical
  constructor
  · intro c n d
    have h : ((Finset.Icc 1 (blocks c n).card).filter
        fun j => 0 < coefficient c n d j) = Finset.Icc 1 (extremum c n d) := by
      ext j
      simp only [mem_filter, mem_Icc, coefficient_pos_iff]
      constructor
      · rintro ⟨⟨hj, _⟩, h⟩
        exact ⟨hj, h⟩
      · rintro ⟨hj, h⟩
        exact ⟨⟨hj, h.trans (extremum_le_blocks c n d)⟩, h⟩
    rw [h, Nat.card_Icc]
    omega
  · intro n k hk
    let p := primeCount n
    let q := ⌊(p : ℝ) / k⌋₊
    let candidates := (range (p + 1)).filter fun d => 0 < coefficient p n d (p + 1)
    let m := (insert (p + 1) candidates).min' (insert_nonempty _ _)
    change p < extremum p n q ↔ m ≤ p ∧ (m : ℝ) * k ≤ (p : ℝ)
    have hq (d : ℕ) : d ≤ q ↔ (d : ℝ) * k ≤ (p : ℝ) :=
      (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg p) hk.le)).trans (le_div_iff₀ hk)
    have hFeasible (d : ℕ) : p < extremum p n d ↔ 0 < coefficient p n d (p + 1) :=
      Nat.succ_le_iff.symm.trans (coefficient_pos_iff p n d (p + 1)).symm
    constructor
    · intro h
      have hmin : p < extremum p n (min q p) :=
        h.trans_le (extremum_le_of_min p n le_rfl)
      have hd : min q p ∈ candidates :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_right q p)),
          (hFeasible _).mp hmin⟩
      have hm : m ≤ min q p := min'_le _ _ (mem_insert_of_mem hd)
      exact ⟨hm.trans (min_le_right q p), (hq m).mp (hm.trans (min_le_left q p))⟩
    · rintro ⟨hmp, hmk⟩
      have hmem : m ∈ insert (p + 1) candidates := min'_mem _ _
      rcases mem_insert.mp hmem with hm | hm
      · omega
      · have hp := (hFeasible m).mpr (mem_filter.mp hm).2
        exact hp.trans_le (extremum_le_of_min p n ((min_le_left m p).trans ((hq m).mpr hmk)))
