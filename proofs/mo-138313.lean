import OMAStatements.S_mo_138313

namespace OMA.Aux138313
open Finset OMA.S_mo_138313

theorem fiber (N R w j : ℕ) (hw : w ≤ N) (hj : j ≤ R) :
    (((range N).powersetCard R).filter (fun S => (S ∩ range w).card = j)).card
      = w.choose j * (N - w).choose (R - j) := by
  have h1 : ((range w).powersetCard j ×ˢ (Ico w N).powersetCard (R - j)).card
      = w.choose j * (N - w).choose (R - j) := by
    rw [card_product, card_powersetCard, card_powersetCard, card_range, Nat.card_Ico]
  rw [← h1]
  refine card_bij' (fun S _ => (S ∩ range w, S \ range w)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSN, hSR⟩, hSj⟩ := hS
    have hc := card_sdiff_add_card_inter S (range w)
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hSj⟩, ?_, by omega⟩
    intro x hx
    simp only [mem_sdiff, mem_range] at hx
    have := hSN hx.1
    simp only [mem_range] at this
    simp only [mem_Ico]; omega
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hA, hAj⟩, hB, hBj⟩ := hp
    have hdis : Disjoint A B := by
      rw [disjoint_left]; intro x hxA hxB
      have h1 := hA hxA; have h2 := hB hxB
      simp only [mem_range] at h1; simp only [mem_Ico] at h2; omega
    have hAB1 : (A ∪ B) ∩ range w = A := by
      ext x; simp only [mem_inter, mem_union, mem_range]; constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · have h2 := hB h; simp only [mem_Ico] at h2; omega
      · intro h; have h1 := hA h; simp only [mem_range] at h1; exact ⟨Or.inl h, h1⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases mem_union.1 hx with h | h
      · have h1 := hA h; simp only [mem_range] at h1 ⊢; omega
      · have h2 := hB h; simp only [mem_Ico] at h2; simp only [mem_range]; omega
    · rw [card_union_of_disjoint hdis]; omega
    · rw [hAB1]; exact hAj
  · intro S _
    ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_range]; tauto
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hA, hAj⟩, hB, hBj⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x; simp only [mem_inter, mem_union, mem_range]; constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · have h2 := hB h; simp only [mem_Ico] at h2; omega
      · intro h; have h1 := hA h; simp only [mem_range] at h1; exact ⟨Or.inl h, h1⟩
    · ext x; simp only [mem_sdiff, mem_union, mem_range]; constructor
      · rintro ⟨h | h, hx⟩
        · have h1 := hA h; simp only [mem_range] at h1; omega
        · exact h
      · intro h; have h2 := hB h; simp only [mem_Ico] at h2; exact ⟨Or.inr h, by omega⟩

theorem char (N n w : ℕ) (hn : 0 < n) (hw : w = min N (2 * n - 1)) (S : Finset ℕ) :
    redFirst N n S ↔ n ≤ (S ∩ range w).card := by
  have id1 : ∀ m, (range m \ S).card + (S ∩ range m).card = m := by
    intro m
    have := card_sdiff_add_card_inter (range m) S
    rw [card_range, inter_comm] at this; exact this
  constructor
  · rintro ⟨m, hmN, h1, h2⟩
    by_cases hm : m ≤ w
    · refine h1.trans (card_le_card ?_)
      intro x hx; simp only [mem_inter, mem_range] at hx ⊢; exact ⟨hx.1, by omega⟩
    · have h3 : (range w \ S).card ≤ (range m \ S).card := by
        apply card_le_card
        intro x hx; simp only [mem_sdiff, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
      have := id1 w; omega
  · intro h
    refine ⟨w, by omega, h, ?_⟩
    have := id1 w; omega

end OMA.Aux138313

open Finset OMA.S_mo_138313 OMA.Aux138313 in
theorem OMA.solution : type_of% @OMA.S_mo_138313.main := by
  intro R B n hn w
  have hw : w = min (R + B) (2 * n - 1) := rfl
  have key : ∀ (inst : DecidablePred (redFirst (R + B) n)),
      (((range (R + B)).powersetCard R).filter (redFirst (R + B) n)).card
        = ∑ j ∈ Icc n (min w R), w.choose j * ((R + B - w).choose (R - j)) := by
    intro inst
    have e1 : ((range (R + B)).powersetCard R).filter (redFirst (R + B) n)
        = ((range (R + B)).powersetCard R).filter (fun S => n ≤ (S ∩ range w).card) := by
      apply filter_congr; intro S _; exact char (R + B) n w hn hw S
    rw [e1, card_eq_sum_card_fiberwise (f := fun S => (S ∩ range w).card)
      (t := Icc n (min w R))]
    · apply sum_congr rfl
      intro j hj
      rw [mem_Icc] at hj
      rw [← fiber (R + B) R w j (by omega) (by omega)]
      congr 1
      ext S; simp only [mem_filter]; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powersetCard] at hS
      simp only [mem_coe, mem_Icc]
      refine ⟨hS.2, le_min ?_ ?_⟩
      · have := card_le_card (inter_subset_right : S ∩ range w ⊆ range w)
        rwa [card_range] at this
      · have := card_le_card (inter_subset_left : S ∩ range w ⊆ S)
        omega
  unfold OMA.S_mo_138313.probability
  rw [key, card_powersetCard, card_range]
