import OMAReductions.R_Erdos835_erdos_835_R1_H2_R1

/-! A signed incidence count forces disjoint blocks to have distinct colors. -/

-- Step Erdos835.erdos_835.R1.H2.R1.H1: hypothesis H1 of reduction Erdos835.erdos_835.R1.H2.R1
-- Credit: @para1lel
-- H1 := let U := (Finset.univ : Finset (Fin 32)).erase 31   ∀ c : Finset (Fin 32) → Fin 17,     (∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,       A ≠ B → (A ∩ B).card = 14 → c A ≠ c B) →     ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15, Disjoint A B → c A ≠ c B

open Finset

private abbrev Bl := Finset (Fin 32)

private theorem small_mass (U T : Bl) (w : Bl → ℤ) (hT : T.card ≤ 14)
    (stars : ∀ R ∈ U.powersetCard 14, ∑ B ∈ (U.powersetCard 15).filter (R ⊆ ·), w B = 0) :
    ∑ B ∈ (U.powersetCard 15).filter (T ⊆ ·), w B = 0 := by
  classical
  let rows := (U.powersetCard 14).filter (T ⊆ ·)
  let cols := (U.powersetCard 15).filter (T ⊆ ·)
  have hs (R) (hr : R ∈ rows) : cols.bipartiteAbove (· ⊆ ·) R = (U.powersetCard 15).filter (R ⊆ ·) := by
    have ht := (mem_filter.mp hr).2
    ext B
    simp only [cols, mem_bipartiteAbove, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ht.trans h.2⟩,h.2⟩⟩
  have hc (B) (hb : B ∈ cols) : (rows.bipartiteBelow (· ⊆ ·) B).card = 15-T.card := by
    obtain ⟨hB,ht⟩ := mem_filter.mp hb
    obtain ⟨hBU,h15⟩ := mem_powersetCard.mp hB
    have he : rows.bipartiteBelow (· ⊆ ·) B = (B.powersetCard 14).filter (T ⊆ ·) := by
      ext R
      simp only [rows, mem_bipartiteBelow, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩, fun h => ⟨⟨⟨h.1.1.trans hBU,h.1.2⟩,h.2⟩,h.1.1⟩⟩
    rw [he, card_filter_powersetCard_subset T B 14 ht hT, h15, ← Nat.choose_symm (show 14-T.card ≤ 15-T.card by omega)]
    rw [show 15-T.card-(14-T.card)=1 by omega, Nat.choose_one_right]
  have eqn := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (s := rows) (t := cols)
    (fun (R B : Bl) => R ⊆ B) (fun _ B => w B)
  have hz : (∑ R ∈ rows, ∑ B ∈ cols.bipartiteAbove (· ⊆ ·) R, w B) = 0 := by
    apply sum_eq_zero
    intro R hr
    rw [hs R hr, stars R (mem_filter.mp hr).1]
  rw [eqn] at hz
  have hr : (∑ B ∈ cols, ∑ _R ∈ rows.bipartiteBelow (· ⊆ ·) B, w B) = (15-(T.card:ℤ))*∑ B ∈ cols, w B := by
    rw [mul_sum]
    apply sum_congr rfl
    intro B hb
    simp [hc B hb, Nat.cast_sub (show T.card ≤ 15 by omega)]
  rw [hr] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by omega)

private theorem johnson (U : Bl) (hu : U.card=31) (c : Bl → Fin 17)
    (good : ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
      A ≠ B → (A ∩ B).card = 14 → c A ≠ c B)
    (A B : Bl) (hA : A ∈ U.powersetCard 15) (hB : B ∈ U.powersetCard 15) (dj : Disjoint A B) : c A ≠ c B := by
  classical
  let F := U.powersetCard 15
  let w := fun C : Bl => (if c C = c A then (17:ℤ) else 0) - 1
  have star (R) (hr : R ∈ U.powersetCard 14) : ∑ C ∈ F.filter (R ⊆ ·), w C = 0 := by
    let D := F.filter (R ⊆ ·)
    obtain ⟨hRU,h14⟩ := mem_powersetCard.mp hr
    have nD : D.card=17 := by
      rw [show D = (U.powersetCard 15).filter (R ⊆ ·) from rfl, card_filter_powersetCard_subset _ _ _ hRU (by omega), hu, h14]; decide
    have inj : Set.InjOn c D := by
      intro X hx Y hy hxy
      by_contra h
      obtain ⟨hX,rX⟩ := mem_filter.mp hx
      obtain ⟨hY,rY⟩ := mem_filter.mp hy
      have lo := card_le_card (subset_inter rX rY)
      have hi : (X ∩ Y).card < X.card := by
        apply card_lt_card
        apply ssubset_of_subset_of_ne inter_subset_left
        intro he
        have hsub : X ⊆ Y := he ▸ (inter_subset_right : X ∩ Y ⊆ Y)
        exact h (eq_of_subset_of_card_le hsub (by rw [(mem_powersetCard.mp hX).2,(mem_powersetCard.mp hY).2]))
      exact good X hX Y hY h (by rw [(mem_powersetCard.mp hX).2] at hi; omega) hxy
    have image : D.image c = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [card_image_of_injOn inj,nD])
    obtain ⟨C,hC,hc⟩ := mem_image.mp (show c A ∈ D.image c by rw [image]; simp)
    have single : D.filter (fun X => c X = c A) = {C} := by
      ext X
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => inj h.1 hC (h.2.trans hc.symm), fun h => h ▸ ⟨hC,hc⟩⟩
    change ∑ C ∈ D, ((if c C = c A then (17:ℤ) else 0)-1) = 0
    rw [sum_sub_distrib, ← sum_filter]
    simp [single,nD]
  have inv := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (s := A.powerset) (t := F)
    (fun (T C : Bl) => T ⊆ C) (fun T C => (-1:ℤ)^T.card * w C)
  have left : (∑ T ∈ A.powerset, ∑ C ∈ F.bipartiteAbove (· ⊆ ·) T, (-1:ℤ)^T.card*w C) = -16 := by
    rw [sum_eq_single A]
    · have s : F.bipartiteAbove (· ⊆ ·) A = {A} := by
        ext X
        simp only [mem_bipartiteAbove,mem_singleton]
        constructor
        · intro h
          exact (eq_of_subset_of_card_le h.2 (by rw [(mem_powersetCard.mp h.1).2,(mem_powersetCard.mp hA).2])).symm
        · rintro rfl
          exact ⟨hA,Subset.rfl⟩
      norm_num [s,w,(mem_powersetCard.mp hA).2]
    · intro T hT ne
      have lt := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hT) ne)
      rw [← mul_sum, show (∑ C ∈ F.bipartiteAbove (· ⊆ ·) T,w C) = 0 from small_mass U T w (by rw [(mem_powersetCard.mp hA).2] at lt; omega) star, mul_zero]
    · simp
  let D := F.filter (Disjoint A)
  have right : (∑ C ∈ F, ∑ T ∈ A.powerset.bipartiteBelow (· ⊆ ·) C, (-1:ℤ)^T.card*w C) = ∑ C ∈ D, w C := by
    rw [show D = F.filter (Disjoint A) from rfl, sum_filter]
    apply sum_congr rfl
    intro C _
    have s : A.powerset.bipartiteBelow (· ⊆ ·) C = (A ∩ C).powerset := by
      ext T
      simp only [mem_bipartiteBelow, mem_powerset, subset_inter_iff]
    rw [s, ← sum_mul, sum_powerset_neg_one_pow_card]
    by_cases h : Disjoint A C <;> simp [h, ← disjoint_iff_inter_eq_empty]
  have dn : D.card = 16 := by
    have s : D = (U \ A).powersetCard 15 := by
      ext C
      simp only [D,F,mem_filter,mem_powersetCard]
      rw [subset_sdiff]
      tauto
    rw [s,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp hA).1, hu,(mem_powersetCard.mp hA).2]; decide
  rw [left,right] at inv
  change -16 = ∑ C ∈ D, ((if c C = c A then (17:ℤ) else 0)-1) at inv
  rw [sum_sub_distrib, ← sum_filter] at inv
  simp [dn] at inv
  intro he
  have pos := card_pos.mpr (show (D.filter (fun C => c C = c A)).Nonempty from ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨hB,dj⟩,he.symm⟩⟩)
  omega

theorem OMA.solution : OMA.R_Erdos835_erdos_835_R1_H2_R1.H1 := by
  intro c good A hA B hB dj
  exact johnson ((univ : Finset (Fin 32)).erase 31) (by decide) c good A B hA hB dj

