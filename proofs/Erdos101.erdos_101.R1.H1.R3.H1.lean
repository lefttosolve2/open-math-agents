import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R1
open scoped Classical

private lemma side_cap (S : Finset ℝ²) (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! hbig
  obtain ⟨U, hs, hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hbig)
  apply h (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

private lemma neighbors (S : Finset ℝ²) (p : ℝ²) (hp : p ∈ S)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ (S.filter (fun q => line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card := by
  apply le_trans _ (card_image_le (f := fun q => line[ℝ,q,p]))
  apply card_le_card
  intro L hL
  obtain ⟨hpL, hfour⟩ := hA L hL
  have hcard : ((S.filter (fun q => q ∈ L)).erase p).card = 3 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp,hpL⟩), four_points hfour]
  obtain ⟨q,hq⟩ := card_pos.mp (hcard.symm ▸ (by decide : 0 < 3))
  obtain ⟨hne, hm⟩ := mem_erase.mp hq
  obtain ⟨hS,hqL⟩ := mem_filter.mp hm
  have he := line_through hfour hqL hpL hne
  exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hS,he.symm ▸ hfour⟩, he⟩

private lemma select_focus {α : Type*} [DecidableEq α] (S P D : Finset α) (R : α → α → Prop)
    (t : ℝ) (ht : 0 < t) (hn : 4 < S.card) (hD : D.card ≤ 4)
    (hlarge : 8 ≤ t * S.card)
    (hrows : ∀ p ∈ P, t * S.card ≤ (S.filter (fun q => R q p)).card) :
    ∃ q ∈ S, q ∉ D ∧ (t / 2) * P.card ≤ (P.filter (R q)).card := by
  let U := S \ D
  have hUne : U.Nonempty := by
    by_contra! he
    have hSD : S ⊆ D := sdiff_eq_empty_iff_subset.mp he
    have := card_le_card hSD
    omega
  let row := fun p => U.filter (fun q => R q p)
  let col := fun q => P.filter (R q)
  have each (p) (hp : p ∈ P) : t / 2 * S.card ≤ (row p).card := by
    have hs : S.filter (fun q => R q p) ⊆ row p ∪ D := by
      intro q hq
      by_cases h : q ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hq).1,h⟩,(mem_filter.mp hq).2⟩)
    have H : (S.filter (fun q => R q p)).card ≤ (row p).card + 4 :=
      (card_le_card hs).trans ((card_union_le ..).trans (by omega))
    have := hrows p hp
    linarith [show ((S.filter (fun q => R q p)).card : ℝ) ≤ (row p).card + 4 by exact_mod_cast H]
  have count : ∑ p ∈ P, (row p).card = ∑ q ∈ U, (col q).card := by
    simp only [row,col,card_filter]
    exact sum_comm
  have lower := sum_le_sum each
  have h' : (P.card : ℝ) * (t/2 * S.card) ≤ ∑ q ∈ U, ((col q).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, ← Nat.cast_sum, count] using lower
  have hu : (U.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (sdiff_subset : U ⊆ S)
  have hav : ∑ _q ∈ U, (t / 2 * P.card) ≤ ∑ q ∈ U, ((col q).card : ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (S.card : ℝ) * (t / 2 * P.card) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring
      _ ≤ _ := h'
  obtain ⟨q,hq,hc⟩ := exists_le_of_sum_le hUne hav
  exact ⟨q,(mem_sdiff.mp hq).1,(mem_sdiff.mp hq).2,hc⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3.H1 := by
  intro t ht
  let b := t / 2
  let η := b * b * b * t / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 5 (max (8/t) (12/η)))
  refine ⟨η,hη,N,?_⟩
  intro S T hn hTS hcap hsize hdeg
  have hbound : max 5 (max (8/t) (12/η)) ≤ (S.card : ℝ) :=
    hN.le.trans (by exact_mod_cast hn)
  have hlarge := (div_le_iff₀ ht).mp ((le_max_left (8/t) (12/η)).trans
    ((le_max_right 5 _).trans hbound))
  have hbudget := (div_le_iff₀ hη).mp ((le_max_right (8/t) (12/η)).trans
    ((le_max_right 5 _).trans hbound))
  have h5 : 5 ≤ S.card := by exact_mod_cast ((le_max_left (5:ℝ) _).trans hbound)
  let R := fun q p : ℝ² => line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  have rows (p) (hp : p ∈ T) : t * S.card ≤ (S.filter (fun q => R q p)).card := by
    obtain ⟨A,hA,hL⟩ := hdeg p hp
    exact hA.trans (by exact_mod_cast neighbors S p (hTS hp) A hL)
  have pick (P D : Finset ℝ²) (hP : P ⊆ T) (hD : D.card ≤ 4) :=
    select_focus S P D R t ht (by omega) hD (by linarith)
      (fun p hp => rows p (hP hp))
  obtain ⟨q₁,h₁,_,c₁⟩ := pick T ∅ (Subset.rfl) (by simp)
  let P₁ := T.filter (R q₁)
  obtain ⟨q₂,h₂,n₂,c₂⟩ := pick P₁ {q₁} (filter_subset ..) (by simp)
  have hne : q₁ ≠ q₂ := by simpa [eq_comm] using n₂
  let P₂ := P₁.filter (R q₂)
  have sub₂ : P₂ ⊆ T := (filter_subset ..).trans (filter_subset ..)
  let side (a b : ℝ²) := S.filter (fun p => p ∈ line[ℝ,a,b])
  obtain ⟨q₃,h₃,n₃,c₃⟩ := pick P₂ (side q₁ q₂) sub₂ (side_cap S hcap ..)
  have hnc : ¬ Collinear ℝ ({q₁,q₂,q₃} : Set ℝ²) := by
    intro h
    exact n₃ (mem_filter.mpr ⟨h₃,h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne⟩)
  let P₃ := P₂.filter (R q₃)
  let bad := side q₁ q₂ ∪ side q₂ q₃ ∪ side q₃ q₁
  let W := P₃ \ bad
  have hbad : bad.card ≤ 12 := by
    dsimp only [bad]
    have := card_union_le (side q₁ q₂) (side q₂ q₃)
    have := card_union_le (side q₁ q₂ ∪ side q₂ q₃) (side q₃ q₁)
    have := side_cap S hcap q₁ q₂
    have := side_cap S hcap q₂ q₃
    have := side_cap S hcap q₃ q₁
    dsimp only [side] at *
    omega
  have hcover : P₃ ⊆ W ∪ bad := by
    intro p hp
    by_cases h : p ∈ bad
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hsum : P₃.card ≤ W.card + 12 :=
    (card_le_card hcover).trans ((card_union_le ..).trans (by omega))
  have subW : W ⊆ T := (sdiff_subset : W ⊆ P₃).trans ((filter_subset ..).trans sub₂)
  refine ⟨q₁,q₂,q₃,h₁,h₂,h₃,hnc,W,subW,?_,?_⟩
  · change b * T.card ≤ (P₁.card : ℝ) at c₁
    change b * P₁.card ≤ (P₂.card : ℝ) at c₂
    change b * P₂.card ≤ (P₃.card : ℝ) at c₃
    have H := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hsize hb.le).trans c₁) hb.le).trans c₂) hb.le).trans c₃
    have H' : (P₃.card : ℝ) ≤ W.card + 12 := by exact_mod_cast hsum
    dsimp only [η] at hbudget ⊢
    linarith
  · intro p hp
    obtain ⟨hP,hd⟩ := mem_sdiff.mp hp
    obtain ⟨hP₂,r₃⟩ := mem_filter.mp hP
    obtain ⟨hP₁,r₂⟩ := mem_filter.mp hP₂
    have hs := hTS (subW hp)
    simp only [bad,side,mem_union,mem_filter,hs,true_and,not_or] at hd
    exact ⟨hd.1.1,hd.1.2,hd.2,(mem_filter.mp hP₁).2,r₂,r₃⟩
