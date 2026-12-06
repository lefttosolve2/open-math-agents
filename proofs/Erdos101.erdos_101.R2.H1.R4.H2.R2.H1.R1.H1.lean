import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T f
  classical
  set P : Finset (α × α) := (T ×ˢ T).filter (fun p => f p.1 = f p.2) with hP
  have h1 : P.card = (T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card := by
    have hsub : P = (T.offDiag.filter (fun p => f p.1 = f p.2)) ∪ T.diag := by
      ext ⟨a, b⟩
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_union,
        Finset.mem_diag]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩
        by_cases hab : a = b
        · right; exact ⟨ha, hab⟩
        · left; exact ⟨⟨ha, hb, hab⟩, h⟩
      · rintro (⟨⟨ha, hb, _⟩, h⟩ | ⟨ha, rfl⟩)
        · exact ⟨⟨ha, hb⟩, h⟩
        · exact ⟨⟨ha, ha⟩, rfl⟩
    rw [hsub, Finset.card_union_of_disjoint, Finset.diag_card]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_diag] at h1 h2
    exact h1.1.2.2 h2.2
  have h2 : P.card = ∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T.image f)]
    · apply Finset.sum_congr rfl
      intro y hy
      have : P.filter (fun p => f p.1 = y) = (T.filter (fun a => f a = y)) ×ˢ (T.filter (fun a => f a = y)) := by
        ext ⟨a, b⟩
        simp only [hP, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, h⟩, h'⟩
          exact ⟨⟨ha, h'⟩, hb, h.symm.trans h'⟩
        · rintro ⟨⟨ha, h'⟩, hb, h''⟩
          exact ⟨⟨⟨ha, hb⟩, by rw [h', h'']⟩, h'⟩
      rw [this, Finset.card_product, sq]
    · intro p hp
      have hp' : p ∈ (T ×ˢ T).filter (fun p : α × α => f p.1 = f p.2) := hp
      rw [Finset.mem_filter, Finset.mem_product] at hp'
      exact Finset.mem_image_of_mem f hp'.1.1
  have h3 : T.card = ∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card :=
    Finset.card_eq_sum_card_image f T
  have h4 : (∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card) ^ 2 ≤
      (T.image f).card * ∑ y ∈ T.image f, (T.filter (fun a => f a = y)).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h5 : T.card ^ 2 ≤ (T.image f).card * ((T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card) := by
    rw [← h1, h2]; rw [h3]; exact h4
  exact_mod_cast h5
