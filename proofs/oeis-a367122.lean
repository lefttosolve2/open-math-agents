import OMAStatements.S_oeis_a367122
import Mathlib

open OMA.S_oeis_a367122 Finset

private theorem card_inter_slice {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (r k : ℕ) :
    ((univ.powersetCard (r + k)).filter (fun q => (q ∩ s).card = r)).card =
      s.card.choose r * (sᶜ).card.choose k := by
  classical
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_nbij' (fun q => (q ∩ s, q \ s)) (fun p => p.1 ∪ p.2)
  · intro q hq
    simp only [mem_coe, mem_filter, mem_powersetCard] at hq
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hq.2⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      simp only [mem_sdiff, mem_compl] at *
      exact hx.2
    · rw [card_sdiff, inter_comm, hq.2, hq.1.2]
      omega
  · intro p hp
    simp only [mem_coe, mem_product, mem_powersetCard] at hp
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    have hd : Disjoint p.1 p.2 := by
      apply disjoint_left.mpr
      intro x hx hy
      have hs := hp.1.1 hx
      have hn := hp.2.1 hy
      simp only [mem_compl] at hn
      exact hn hs
    have hi : (p.1 ∪ p.2) ∩ s = p.1 := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hs⟩
        · exact h
        · have hn : x ∉ s := by simpa using hp.2.1 h
          exact False.elim (hn hs)
      · intro h
        exact ⟨Or.inl h, hp.1.1 h⟩
    constructor
    · rw [card_union_of_disjoint hd, hp.1.2, hp.2.2]
    · rw [hi, hp.1.2]
  · intro q hq
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    simp only [mem_coe, mem_product, mem_powersetCard] at hp
    have h1 : (p.1 ∪ p.2) ∩ s = p.1 := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hs⟩
        · exact h
        · have hn : x ∉ s := by simpa using hp.2.1 h
          exact False.elim (hn hs)
      · intro h
        exact ⟨Or.inl h, hp.1.1 h⟩
    have h2 : (p.1 ∪ p.2) \ s = p.2 := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hs⟩
        · exact False.elim (hs (hp.1.1 h))
        · exact h
      · intro h
        exact ⟨Or.inr h, by simpa using hp.2.1 h⟩
    exact Prod.ext h1 h2

private theorem side_card (n : ℕ) (i : Fin 4) : (side n i).card = n + 2 := by
  simp [side, Nat.add_comm]

private theorem inter_side (n : ℕ) {i j : Fin 4} (h : i ≠ j) :
    ((side n i) ∩ side n j).card ≤ 1 := by
  apply card_le_one_iff.mpr
  rintro (a | ⟨a,k⟩) (b | ⟨b,l⟩) h₁ h₂
  · simp [side] at h₁ h₂
    congr
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  · simp [side] at h₂
    aesop
  · simp [side] at h₁
    aesop
  · simp [side] at h₁
    aesop

private theorem family_total {α : Type*} [DecidableEq α]
    (all : Finset α) (bad : Fin 4 → Finset α) (good : Finset α)
    (hgood : good = all \ (univ.biUnion bad))
    (hsub : ∀ i, bad i ⊆ all)
    (hdis : ∀ i j, i ≠ j → Disjoint (bad i) (bad j))
    (c : ℕ) (hcard : ∀ i, (bad i).card = c) :
    good.card + 4 * c = all.card := by
  have hU : univ.biUnion bad ⊆ all := biUnion_subset.mpr (fun i _ => hsub i)
  have hd : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint bad :=
    fun i _ j _ h => hdis i j h
  have hu : (univ.biUnion bad).card = 4*c := by
    rw [card_biUnion hd]
    simp [hcard]
  rw [hgood, ← hu, card_sdiff_of_subset hU]
  exact Nat.sub_add_cancel (card_le_card hU)

private theorem chords_count (n : ℕ) :
    (chords n).card + 4 * (n+2).choose 2 = (4*n+4).choose 2 := by
  have hf : (Fintype.card (Point n)) = 4*n+4 := by simp [Point, Nat.add_comm]
  have h := family_total ((univ : Finset (Point n)).powersetCard 2)
      (fun i => (side n i).powersetCard 2) (chords n) ?_ ?_ ?_ ((n+2).choose 2) ?_
  · simpa [card_powersetCard, hf] using h
  · ext q
    simp [chords, mem_powersetCard]
    aesop
  · intro i q hq
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hq).2⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro q hqi hqj
    have hi := mem_powersetCard.mp hqi
    have hj := mem_powersetCard.mp hqj
    have hq : q ⊆ side n i ∩ side n j := subset_inter hi.1 hj.1
    have hc := (card_le_card hq).trans (inter_side n hij)
    omega
  · intro i
    rw [card_powersetCard, side_card]

private def bad4 (n : ℕ) (i : Fin 4) : Finset (Finset (Point n)) :=
  (univ.powersetCard 4).filter (fun q => 3 ≤ (q ∩ side n i).card)

private theorem crossings_count (n : ℕ) (c : ℕ)
    (hc : ∀ i, (bad4 n i).card = c) :
    (crossings n).card + 4*c = (4*n+4).choose 4 := by
  have hf : (Fintype.card (Point n)) = 4*n+4 := by simp [Point, Nat.add_comm]
  have h := family_total ((univ : Finset (Point n)).powersetCard 4)
    (bad4 n) (crossings n) ?_ ?_ ?_ c hc
  · simpa [card_powersetCard, hf] using h
  · ext q
    simp only [crossings, bad4, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hq, hc⟩
      exact ⟨hq, fun ⟨i, _, hi⟩ => by have := hc i; omega⟩
    · rintro ⟨hq, hc⟩
      exact ⟨hq, fun i => by
        by_contra! hbad
        exact hc ⟨i, hq, hbad⟩⟩
  · intro i
    exact filter_subset _ _
  · intro i j hij
    apply disjoint_left.mpr
    intro q hi hj
    have hqi := mem_filter.mp hi
    have hqj := mem_filter.mp hj
    have hq := (mem_powersetCard.mp hqi.1).2
    have hu : (q ∩ side n i) ∪ (q ∩ side n j) ⊆ q := union_subset inter_subset_left inter_subset_left
    have hs : (q ∩ side n i) ∩ (q ∩ side n j) ⊆ side n i ∩ side n j :=
      inter_subset_inter inter_subset_right inter_subset_right
    have h₁ := card_le_card hu
    have h₂ := (card_le_card hs).trans (inter_side n hij)
    have h₃ := card_inter_add_card_union (q ∩ side n i) (q ∩ side n j)
    omega

private theorem bad4_count (n : ℕ) (i : Fin 4) :
    (bad4 n i).card = (n+2).choose 3 * (3*n+2) + (n+2).choose 4 := by
  let s := side n i
  let f := (univ.powersetCard 4).filter (fun q : Finset (Point n) => (q ∩ s).card = 3)
  have hf : bad4 n i = f ∪ s.powersetCard 4 := by
    ext q
    simp only [bad4, f, mem_filter, mem_union, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hq, hi⟩
      change 3 ≤ (q ∩ s).card at hi
      have hle := card_le_card (inter_subset_left (s₁ := q) (s₂ := s))
      by_cases h : (q ∩ s).card = 3
      · exact Or.inl ⟨hq, h⟩
      · have he : q ∩ s = q := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact Or.inr ⟨he ▸ inter_subset_right, hq⟩
    · rintro (⟨hq, hi⟩ | ⟨hs, hq⟩)
      · exact ⟨hq, by change 3 ≤ (q∩s).card; omega⟩
      · refine ⟨hq, ?_⟩
        change 3 ≤ (q∩s).card
        rw [inter_eq_left.mpr hs, hq]
        decide
  have hd : Disjoint f (s.powersetCard 4) := by
    apply disjoint_left.mpr
    intro q hq hq'
    have h3 := (mem_filter.mp hq).2
    have h4 := mem_powersetCard.mp hq'
    rw [inter_eq_left.mpr h4.1, h4.2] at h3
    omega
  have hs : s.card = n+2 := side_card n i
  have hsc : sᶜ.card = 3*n+2 := by
    rw [card_compl, hs]
    simp [Point]
    omega
  have h3 := card_inter_slice s 3 1
  change f.card = s.card.choose 3 * (sᶜ).card.choose 1 at h3
  rw [hf, card_union_of_disjoint hd, h3, card_powersetCard, hs, hsc, Nat.choose_one_right]

private theorem choose_step (m k : ℕ) (hk : k ≤ m) :
    (m.choose (k+1) : ℚ) * ((k:ℚ)+1) = (m.choose k : ℚ)*((m:ℚ)-k) := by
  exact_mod_cast Nat.choose_succ_right_eq m k

private theorem choose3 (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 3 : ℚ) = (m:ℚ) * ((m:ℚ)-1) * ((m:ℚ)-2) / 6 := by
  have h := choose_step m 2 hm
  rw [Nat.cast_choose_two] at h
  norm_num at h
  linarith [h]

private theorem choose4 (m : ℕ) (hm : 3 ≤ m) :
    (m.choose 4 : ℚ) = (m:ℚ) * ((m:ℚ)-1) * ((m:ℚ)-2) * ((m:ℚ)-3) / 24 := by
  have h := choose_step m 3 hm
  rw [choose3 m (by omega)] at h
  norm_num at h
  nlinarith [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a367122.main := by
  intro n
  have h₂ := chords_count n
  have h₄ := crossings_count n _ (bad4_count n)
  have hc : (Fintype.card (Point n)) = 4*n+4 := by simp [Point, Nat.add_comm]
  unfold a
  rw [hc]
  have h2 : ((chords n).card : ℚ) + 4 * ((n+2).choose 2 : ℚ) =
      ((4*n+4).choose 2 : ℚ) := by exact_mod_cast h₂
  have h4 : ((crossings n).card : ℚ) + 4 * (((n+2).choose 3 : ℚ) * (3*(n:ℚ)+2) +
      ((n+2).choose 4 : ℚ)) = ((4*n+4).choose 4 : ℚ) := by exact_mod_cast h₄
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at h2
  by_cases h : n = 0
  · subst n
    decide +kernel
  · rw [choose3 _ (by omega), choose4 _ (by omega), choose4 _ (by omega)] at h4
    push_cast at h2 h4 ⊢
    linarith