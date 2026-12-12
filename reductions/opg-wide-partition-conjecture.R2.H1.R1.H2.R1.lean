import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R1

-- Reduction opg-wide-partition-conjecture.R2.H1.R1.H2.R1 of step opg-wide-partition-conjecture.R2.H1.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H2_R1

open OMA.S_opg_wide_partition_conjecture
open Finset

/-!
Delete a longest row of length L. A fixed Latin filling of the remaining
rows forbids a bipartite graph on L columns and L symbols. A rectangle
of forbidden edges has side sizes a,b. We prove both profile inequalities
a <= number of rows of length >= b and b <= number of rows of length >= a.
If every such rectangle has a+b <= L, Hall extends this very filling.
-/

theorem row_index {m : Multiset ℕ} {i j : ℕ} (h : j < rowLen m i) : i < m.card := by
  by_contra! he
  have ht : (sortedParts m).length ≤ i := by simpa [sortedParts] using he
  rw [rowLen, List.getD_eq_default _ _ ht] at h
  omega

theorem large_member {L : ℕ} {A : Finset (Fin L)} (ha : A.Nonempty) :
    ∃ x ∈ A, A.card ≤ x.val + 1 := by
  obtain ⟨x,hx,hm⟩ := A.exists_max_image Fin.val ha
  refine ⟨x,hx,?_⟩
  have hk : A.card ≤ (range (x.val + 1)).card :=
    card_le_card_of_injOn Fin.val
      (fun y hy => mem_range.mpr (Nat.lt_succ_of_le (hm y hy)))
      Fin.val_injective.injOn
  simpa using hk

theorem blocked_profile {m : Multiset ℕ} {L : ℕ} {T : ℕ → ℕ → ℕ}
    (hr : ∀ i, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i)))
    (A B : Finset (Fin L)) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1) :
    A.card ≤ ((range m.card).filter fun i => B.card ≤ rowLen m i).card ∧
    B.card ≤ ((range m.card).filter fun i => A.card ≤ rowLen m i).card := by
  obtain ⟨y,hy,hby⟩ := large_member hb
  obtain ⟨x,hx,hax⟩ := large_member ha
  constructor
  · have he : ∀ u ∈ A, ∃ i, u.val < rowLen m i ∧ T i u.val = y.val + 1 :=
      fun u hu => h u hu y hy
    choose! f hf hg using he
    apply card_le_card_of_injOn f
    · intro u hu
      refine mem_filter.mpr ⟨mem_range.mpr (row_index (hf u hu)), ?_⟩
      have ht := (mem_Icc.mp ((hr _).1 _ (hf u hu))).2
      rw [hg u hu] at ht
      exact hby.trans ht
    · intro u hu v hv huv
      have hv' := hf v hv
      have he' := hg v hv
      rw [← huv] at hv' he'
      exact Fin.ext ((hr _).2 (hf u hu) hv' ((hg u hu).trans he'.symm))
  · have he : ∀ v ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = v.val + 1 :=
      fun v hv => h x hx v hv
    choose! g hg hk using he
    apply card_le_card_of_injOn g
    · intro v hv
      exact mem_filter.mpr ⟨mem_range.mpr (row_index (hg v hv)), hax.trans (hg v hv)⟩
    · intro u hu v hv huv
      have he' := hk u hu
      rw [huv, hk v hv] at he'
      exact Fin.ext (Nat.succ.inj he'.symm)

theorem extend_by_hall {m : Multiset ℕ} {L : ℕ} (hl : ∀ p ∈ m, p ≤ L)
    (T : ℕ → ℕ → ℕ)
    (hr : ∀ i, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i)))
    (hc : ∀ i k j, i ≠ k → j < rowLen m i → j < rowLen m k → T i j ≠ T k j)
    (hrect : ∀ A B : Finset (Fin L),
      (∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1) →
      A.card + B.card ≤ L) : IsLatin (L ::ₘ m) := by
  classical
  let t : Fin L → Finset (Fin L) := fun x =>
    univ.filter fun y => ¬ ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1
  have hall : ∀ A : Finset (Fin L), A.card ≤ (A.biUnion t).card := by
    intro A
    have hcpl := card_sdiff_add_card_eq_card (subset_univ (A.biUnion t))
    rw [card_univ, Fintype.card_fin] at hcpl
    have h := hrect A (univ \ A.biUnion t) (by
      intro x hx y hy
      by_contra hn
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hn⟩⟩))
    omega
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let g (j : ℕ) := if h : j < L then (f ⟨j,h⟩).val + 1 else 0
  have h0 : rowLen (L ::ₘ m) 0 = L := by
    simp [rowLen, sortedParts, Multiset.sort_cons L m (· ≥ ·) hl]
  have hs (i : ℕ) : rowLen (L ::ₘ m) (i+1) = rowLen m i := by
    simp [rowLen, sortedParts, Multiset.sort_cons L m (· ≥ ·) hl]
  have hg (i j : ℕ) (hj : j < L) (hj' : j < rowLen m i) : g j ≠ T i j := by
    intro he
    exact (mem_filter.mp (hf ⟨j,hj⟩)).2 ⟨i,hj',by simpa [g,hj] using he.symm⟩
  refine ⟨(fun i => Nat.casesOn i g T), ?_, ?_⟩
  · rintro (_|i)
    · change (∀ j < rowLen (L ::ₘ m) 0, g j ∈ _) ∧ Set.InjOn g _
      rw [h0]
      constructor
      · intro j hj
        simp only [g, dif_pos hj]
        exact mem_Icc.mpr ⟨by omega, (f ⟨j,hj⟩).isLt⟩
      · intro a ha b hb he
        change a < L at ha
        change b < L at hb
        simp only [g, dif_pos ha, dif_pos hb, Nat.add_right_cancel_iff] at he
        exact congrArg Fin.val (hi (Fin.ext he))
    · rw [hs]
      exact hr i
  · rintro (_|i) (_|k) j hne hj hk
    · exact False.elim (hne rfl)
    · rw [h0] at hj
      rw [hs] at hk
      exact hg k j hj hk
    · rw [hs] at hj
      rw [h0] at hk
      exact (hg i j hk hj).symm
    · rw [hs] at hj hk
      exact hc i k j (fun he => hne (congrArg Nat.succ he)) hj hk

/-- A direct consequence needing neither wideness nor any repair lemma. -/
theorem extend_long_row {m : Multiset ℕ} {L : ℕ} (hl : ∀ p ∈ m, p ≤ L)
    (hlen : 2 * m.card ≤ L) (ht : IsLatin m) : IsLatin (L ::ₘ m) := by
  obtain ⟨T,hr,hc⟩ := ht
  apply extend_by_hall hl T hr hc
  intro A B h
  have ha : A.card ≤ L := by simpa using card_le_univ A
  have hb : B.card ≤ L := by simpa using card_le_univ B
  by_contra! bad
  obtain ⟨p,q⟩ := blocked_profile hr A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) h
  have u := p.trans (card_filter_le _ _)
  have v := q.trans (card_filter_le _ _)
  rw [card_range] at u v
  omega

/-- A full square obstruction uses every row in each column. -/
theorem saturated {m : Multiset ℕ} {L : ℕ} {T : ℕ → ℕ → ℕ}
    (A B : Finset (Fin L)) (hb : B.card = m.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1)
    {x : Fin L} (hx : x ∈ A) {i : ℕ} (hi : i < m.card) :
    x.val < rowLen m i ∧ ∃ y ∈ B, T i x.val = y.val + 1 := by
  have ex : ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1 := h x hx
  choose! f hf hg using ex
  have hs : Set.SurjOn f ↑B ↑(range m.card) := by
    apply surjOn_of_injOn_of_card_le
    · exact fun y hy => mem_range.mpr (row_index (hf y hy))
    · intro u hu v hv he
      have hu' := hg u hu
      rw [he, hg v hv] at hu'
      exact Fin.ext (Nat.succ.inj hu'.symm)
    · rw [card_range,hb]
  obtain ⟨y,hy,rfl⟩ := hs (mem_range.mpr hi)
  exact ⟨hf y hy,y,hy,hg y hy⟩

/-- In a (2r-1)-square any r by r obstruction after the swap would
contain the newly freed cell. Apply also with the sides exchanged. -/
theorem forced_corner {L r : ℕ} (hl : L < 2*r) (hr : 1 < r)
    {A B C D : Finset (Fin L)} (ha : A.card = r) (hb : B.card = r)
    (hc : C.card = r) (hd : D.card = r) {x y : Fin L} (hx : x ∈ A)
    (left : ∀ u ∈ C, u ∈ A → u ≠ x → D ⊆ B)
    (right : ∀ v ∈ D, v ∈ B → v ≠ y → C ⊆ A) : x ∈ C := by
  by_contra hn
  have hov : ¬ Disjoint C A := by
    intro he
    have hle : (C ∪ A).card ≤ L := by simpa using card_le_univ (C ∪ A)
    rw [card_union_of_disjoint he,hc,ha] at hle
    omega
  obtain ⟨u,hu,hua⟩ := not_disjoint_iff.mp hov
  have hDB : D = B := eq_of_subset_of_card_le
    (left u hu hua (fun e => hn (e ▸ hu))) (by omega)
  obtain ⟨v,hv,hvy⟩ : ∃ v ∈ D, v ≠ y := by
    by_contra! hn'
    have ht : D.card ≤ 1 := card_le_one.mpr (fun a h b k => (hn' a h).trans (hn' b k).symm)
    omega
  have hCA : C = A := eq_of_subset_of_card_le (right v hv (hDB ▸ hv) hvy) (by omega)
  exact hn (hCA.symm ▸ hx)

theorem big_rectangle {m : Multiset ℕ} {L : ℕ} {T : ℕ → ℕ → ℕ}
    (hr : ∀ i, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i)))
    (he : 2 * m.card = L + 1) (A B : Finset (Fin L))
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1)
    (bad : L < A.card + B.card) : A.card = m.card ∧ B.card = m.card := by
  have ha : A.card ≤ L := by simpa using card_le_univ A
  have hb : B.card ≤ L := by simpa using card_le_univ B
  obtain ⟨p,q⟩ := blocked_profile hr A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) h
  have u := p.trans (card_filter_le _ _)
  have v := q.trans (card_filter_le _ _)
  rw [card_range] at u v
  omega

/-- At the borderline, a single transposition in a long row suffices.
The tail must have two distinct lengths, as it does in the target. -/
theorem borderline {m : Multiset ℕ} {L : ℕ} (hl : ∀ p ∈ m, p ≤ L)
    (he : 2 * m.card = L + 1)
    (hh : ∃ a b, a ≠ b ∧ 2 ≤ (L ::ₘ m).count a ∧ 2 ≤ (L ::ₘ m).count b)
    (ht : IsLatin m) : IsLatin (L ::ₘ m) := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := hh
  have hmany : 1 < m.card := by
    have ha' := Multiset.count_le_card a m
    have hb' := Multiset.count_le_card b m
    rw [Multiset.count_cons] at ha hb
    split at ha <;> split at hb <;> omega
  have in_tail (p : ℕ) (hp : 2 ≤ (L ::ₘ m).count p) :
      ∃ i, i < m.card ∧ rowLen m i = p := by
    rw [Multiset.count_cons] at hp
    have hm : p ∈ m := Multiset.count_pos.mp (by split at hp <;> omega)
    have hm' : p ∈ sortedParts m := by simpa [sortedParts] using hm
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hm'
    exact ⟨i, by simpa [sortedParts] using hi, by rw [rowLen,List.getD_eq_getElem _ _ hi,hi']⟩
  obtain ⟨T,hr,hc⟩ := ht
  by_cases ex : ∃ A B : Finset (Fin L), L < A.card + B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1
  case neg =>
    exact extend_by_hall hl T hr hc (fun A B h => le_of_not_gt (fun h' => ex ⟨A,B,h',h⟩))
  obtain ⟨A,B,bad,blk⟩ := ex
  obtain ⟨hA,hB⟩ := big_rectangle hr he A B blk bad
  have inside (i) (hi : i < m.card) (u : Fin L) (hu : u ∈ A) :=
    saturated A B hB blk hu hi
  have outside (i j : ℕ) (hj : j < rowLen m i)
      (ho : ∀ u ∈ A, u.val ≠ j) (v : Fin L) (hv : v ∈ B) : T i j ≠ v.val + 1 := by
    let f (u : Fin L) := T i u.val
    have hi := row_index hj
    have hsur : Set.SurjOn f ↑A ↑(B.image (fun v => v.val + 1)) := by
      apply surjOn_of_injOn_of_card_le
      · intro u hu
        obtain ⟨v,hv,he'⟩ := (inside i hi u hu).2
        exact mem_image.mpr ⟨v,hv,he'.symm⟩
      · intro u hu w hw he'
        exact Fin.ext ((hr i).2 (inside i hi u hu).1 (inside i hi w hw).1 he')
      · exact card_image_le.trans (by omega)
    obtain ⟨u,hu,hu'⟩ := hsur (mem_image.mpr ⟨v,hv,rfl⟩)
    intro eq
    exact ho u hu ((hr i).2 (inside i hi u hu).1 hj (hu'.trans eq.symm))
  obtain ⟨w,hw,hw'⟩ := large_member (show A.Nonempty from card_pos.mp (by omega))
  have low (i) (hi : i < m.card) : m.card ≤ rowLen m i := by
    rw [← hA]
    exact hw'.trans (inside i hi w hw).1
  obtain ⟨i,hi,hlen⟩ : ∃ i, i < m.card ∧ m.card < rowLen m i := by
    obtain ⟨i,hi,ei⟩ := in_tail a ha
    obtain ⟨j,hj,ej⟩ := in_tail b hb
    have li := low i hi
    have lj := low j hj
    by_cases h : m.card < rowLen m i
    · exact ⟨i,hi,h⟩
    exact ⟨j,hj,by omega⟩
  obtain ⟨k,hk',hko⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image Fin.val).card < (range (rowLen m i)).card from
      lt_of_le_of_lt card_image_le (by rw [card_range,hA]; exact hlen))
  have hk := mem_range.mp hk'
  have out (u : Fin L) (hu : u ∈ A) : u.val ≠ k :=
    fun h => hko (mem_image.mpr ⟨u,hu,h⟩)
  let x := w
  have hx : x ∈ A := hw
  obtain ⟨hxi,y,hy,hxy⟩ := inside i hi x hx
  let U (s j : ℕ) := if s = i then T i (Equiv.swap x.val k j) else T s j
  have unchanged (s j : ℕ) (h : s ≠ i) : U s j = T s j := if_neg h
  have atx : U i x.val = T i k := by simp [U]
  have atk : U i k = y.val + 1 := by simp [U,hxy]
  have rest (s j : ℕ) (h : j ≠ x.val) (h' : j ≠ k) : U s j = T s j := by
    by_cases hsi : s = i
    · subst s
      simp [U,Equiv.swap_apply_of_ne_of_ne h h']
    exact unchanged s j hsi
  have rows : ∀ s, (∀ j < rowLen m s, U s j ∈ Icc 1 (rowLen m s)) ∧
      Set.InjOn (U s) (Set.Iio (rowLen m s)) := by
    intro s
    by_cases hsi : s = i
    · subst s
      have hmap (j) (hj : j < rowLen m i) : Equiv.swap x.val k j < rowLen m i := by
        by_cases h : j = x.val
        · simpa [h] using hk
        by_cases h' : j = k
        · simpa [h'] using hxi
        rwa [Equiv.swap_apply_of_ne_of_ne h h']
      constructor
      · intro j hj
        simpa [U] using (hr i).1 _ (hmap j hj)
      · intro u hu v hv huv
        simp only [U, if_true] at huv
        exact (Equiv.swap x.val k).injective ((hr i).2 (hmap u hu) (hmap v hv) huv)
    · simpa [U,hsi] using hr s
  have diff (s j : ℕ) (hsi : s ≠ i) (hj : j < rowLen m i) (hs : j < rowLen m s) :
      U i j ≠ U s j := by
    rw [unchanged s j hsi]
    by_cases h : j = x.val
    · subst j
      obtain ⟨v,hv,hv'⟩ := (inside s (row_index hs) x hx).2
      rw [atx,hv']
      exact outside i k hk out v hv
    by_cases h' : j = k
    · subst j
      rw [atk]
      exact Ne.symm (outside s k hs out y hy)
    rw [rest i j h h']
    exact hc i s j (Ne.symm hsi) hj hs
  have cols : ∀ s t j, s ≠ t → j < rowLen m s → j < rowLen m t → U s j ≠ U t j := by
    intro s t j hst hs ht
    by_cases he' : s = i
    · subst s
      exact diff t j (Ne.symm hst) hs ht
    by_cases ht' : t = i
    · subst t
      exact Ne.symm (diff s j hst ht hs)
    rw [unchanged s j he',unchanged t j ht']
    exact hc s t j hst hs ht
  apply extend_by_hall hl U rows cols
  intro C D block
  by_contra! big
  obtain ⟨hC,hD⟩ := big_rectangle rows he C D block big
  have left (u : Fin L) (hu : u ∈ C) (ha' : u ∈ A) (hne : u ≠ x) : D ⊆ B := by
    intro v hv
    obtain ⟨s,hs,hs'⟩ := block u hu v hv
    rw [rest s _ (fun e => hne (Fin.ext e)) (out u ha')] at hs'
    obtain ⟨z,hz,hz'⟩ := (inside s (row_index hs) u ha').2
    have eq : z = v := Fin.ext (Nat.succ.inj (hz'.symm.trans hs'))
    exact eq ▸ hz
  have right (v : Fin L) (hv : v ∈ D) (hb' : v ∈ B) (hne : v ≠ y) : C ⊆ A := by
    intro u hu
    by_contra hn
    have ho (z : Fin L) (hz : z ∈ A) : z.val ≠ u.val := fun e => hn (Fin.ext e ▸ hz)
    obtain ⟨s,hs,hs'⟩ := block u hu v hv
    apply outside s u.val hs ho v hb'
    by_cases hk' : u.val = k
    · by_cases hsi : s = i
      · subst s
        rw [hk',atk] at hs'
        exact False.elim (hne (Fin.ext (Nat.succ.inj hs'.symm)))
      rwa [unchanged s _ hsi] at hs'
    rwa [rest s _ (Ne.symm (ho x hx)) hk'] at hs'
  have xx := forced_corner (by omega) hmany hA hB hC hD hx left right
  have yy := forced_corner (by omega) hmany hB hA hD hC hy right left
  obtain ⟨s,hs,hs'⟩ := block x xx y yy
  by_cases hsi : s = i
  · subst s
    rw [atx] at hs'
    exact outside i k hk out y hy hs'
  rw [unchanged s _ hsi] at hs'
  exact hc s i x.val hsi hs hxi (hs'.trans hxy.symm)

/-- Deleting L leaves only one repeated size. We need only the smaller
tableau, with no constraints on how it is filled. -/
def H1 : Prop :=
  ∀ (m : Multiset ℕ) (L : ℕ), (∀ p ∈ m, 0 < p ∧ p ≤ L) →
    m.count L = 1 → (∃ b, b ≠ L ∧ 2 ≤ m.count b ∧
      ∀ c, 2 ≤ m.count c → c = b) →
    IsWide (L ::ₘ m) → IsLatin m

/-- Repair at the current worst rectangle size d. Only the dense profile
is at issue. The new filling may still have obstructions of smaller size. -/
def H2 : Prop :=
  ∀ (m : Multiset ℕ) (L : ℕ), (∀ p ∈ m, 0 < p ∧ p ≤ L) →
    (∃ a b, a ≠ b ∧ 2 ≤ (L ::ₘ m).count a ∧ 2 ≤ (L ::ₘ m).count b) →
    IsWide (L ::ₘ m) → L + 1 < 2 * m.card →
    ∀ (T : ℕ → ℕ → ℕ),
    (∀ i, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))) →
    (∀ i k j, i ≠ k → j < rowLen m i → j < rowLen m k → T i j ≠ T k j) →
    ∀ d : ℕ, L < d →
    (∀ A B : Finset (Fin L),
      (∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1) →
      A.card + B.card ≤ d) →
    ∀ A B : Finset (Fin L), A.card + B.card = d →
    A.card ≤ ((range m.card).filter fun i => B.card ≤ rowLen m i).card →
    B.card ≤ ((range m.card).filter fun i => A.card ≤ rowLen m i).card →
    (∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1) →
    ∃ U : ℕ → ℕ → ℕ,
      (∀ i, (∀ j < rowLen m i, U i j ∈ Icc 1 (rowLen m i)) ∧
        Set.InjOn (U i) (Set.Iio (rowLen m i))) ∧
      (∀ i k j, i ≠ k → j < rowLen m i → j < rowLen m k → U i j ≠ U k j) ∧
      ∀ C D : Finset (Fin L),
        (∀ x ∈ C, ∀ y ∈ D, ∃ i, x.val < rowLen m i ∧ U i x.val = y.val + 1) →
        C.card + D.card < d

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R1.H2 := by
  intro base repair n lam hmulti _ hw
  suffices solve : ∀ s : Multiset ℕ, (∀ p ∈ s, 0 < p) →
      (∃ a b, a ≠ b ∧ 2 ≤ s.count a ∧ 2 ≤ s.count b) → IsWide s → IsLatin s from
    solve lam.parts (fun _ hp => lam.parts_pos hp) hmulti hw
  intro s
  induction s using (measure (fun m : Multiset ℕ => m.card)).wf.induction with
  | h s ih =>
    intro hp hm hs
    have hne : s ≠ 0 := by
      rintro rfl
      simp at hm
    obtain ⟨L,m,he,hl⟩ : ∃ L m, s = L ::ₘ m ∧ ∀ p ∈ m, p ≤ L := by
      have htop := OMA.R_opg_wide_partition_conjecture_R2_H1_R1.sup_mem_of_ne_zero hne
      exact ⟨s.sup, s.erase s.sup, (Multiset.cons_erase htop).symm,
        fun p h => Multiset.le_sup (Multiset.mem_of_mem_erase h)⟩
    subst s
    have hsub := Multiset.le_cons_self m L
    have hpos (p) (h : p ∈ m) : 0 < p ∧ p ≤ L :=
      ⟨hp p (Multiset.mem_cons_of_mem h), hl p h⟩
    have smaller : IsLatin m := by
      by_cases hd : ∃ a b, a ≠ b ∧ 2 ≤ m.count a ∧ 2 ≤ m.count b
      · exact ih m (by change m.card < (L ::ₘ m).card; simp)
          (fun p h => (hpos p h).1) hd (fun u hu => hs u (hu.trans hsub))
      have hf (b) (hb : b ≠ L) (hc : 2 ≤ m.count b) (ht : 2 ≤ (L ::ₘ m).count L) :
          IsLatin m := by
        have uniq (c) (h : 2 ≤ m.count c) : c = b := by
          by_contra hn
          exact hd ⟨c,b,hn,h,hc⟩
        have hn : ¬ 2 ≤ m.count L := fun h => hb (uniq L h).symm
        simp at ht
        exact base m L hpos (by omega) ⟨b,hb,hc,uniq⟩ hs
      obtain ⟨a,b,hab,ha,hb⟩ := hm
      by_cases h1 : a = L
      · subst a
        exact hf b (Ne.symm hab) (by simpa [Multiset.count_cons,Ne.symm hab] using hb) ha
      have ha' : 2 ≤ m.count a := by simpa [Multiset.count_cons,h1] using ha
      by_cases h2 : b = L
      · subst b
        exact hf a h1 ha' hb
      exact False.elim (hd ⟨a,b,hab,ha',by simpa [Multiset.count_cons,h2] using hb⟩)
    by_cases hlong : 2 * m.card ≤ L
    · exact extend_long_row hl hlong smaller
    by_cases hedge : 2 * m.card = L + 1
    · exact borderline hl hedge hm smaller
    have dense : L + 1 < 2 * m.card := by omega
    have size (A : Finset (Fin L)) : A.card ≤ L := by
      simpa using card_le_univ A
    suffices descend : ∀ d : ℕ, ∀ T : ℕ → ℕ → ℕ,
        (∀ i, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
          Set.InjOn (T i) (Set.Iio (rowLen m i))) →
        (∀ i k j, i ≠ k → j < rowLen m i → j < rowLen m k → T i j ≠ T k j) →
        (∀ A B : Finset (Fin L),
          (∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1) →
          A.card + B.card ≤ d) → IsLatin (L ::ₘ m) by
      obtain ⟨T,hr,hc⟩ := smaller
      exact descend (L+L) T hr hc (fun A B _ => Nat.add_le_add (size A) (size B))
    intro d
    induction d with
    | zero =>
      intro T hr hc bound
      exact extend_by_hall hl T hr hc (fun A B h => (bound A B h).trans (Nat.zero_le _))
    | succ d prev =>
      intro T hr hc bound
      by_cases hd : d + 1 ≤ L
      · exact extend_by_hall hl T hr hc (fun A B h => (bound A B h).trans hd)
      by_cases ex : ∃ A B : Finset (Fin L), A.card + B.card = d+1 ∧
          ∀ x ∈ A, ∀ y ∈ B, ∃ i, x.val < rowLen m i ∧ T i x.val = y.val + 1
      · obtain ⟨A,B,hsum,hblk⟩ := ex
        have ha := size A
        have hb := size B
        obtain ⟨p,q⟩ := blocked_profile hr A B (card_pos.mp (by omega))
          (card_pos.mp (by omega)) hblk
        obtain ⟨U,hu,hv,hw'⟩ :=
          repair m L hpos hm hs dense T hr hc (d+1) (by omega) bound A B hsum p q hblk
        exact prev U hu hv (fun C D h => Nat.le_of_lt_succ (hw' C D h))
      apply prev T hr hc
      intro A B h
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound A B h) (fun he => ex ⟨A,B,he,h⟩))

end OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H2_R1
