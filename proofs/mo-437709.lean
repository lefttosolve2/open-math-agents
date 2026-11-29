import OMAStatements.S_mo_437709
import Mathlib

namespace OMA.P437709

open Finset

theorem bound (F : Finset (Finset ℕ)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    2 * F.offDiag.card ≤
      3 * (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card := by
  classical
  set D := F.offDiag.filter (fun p => ¬ (p.1 ∩ p.2).Nonempty) with hD
  set I := F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) with hI
  have hsplit : F.offDiag.card = D.card + I.card := by
    rw [hD, hI]
    have := Finset.card_filter_add_card_filter_not (s := F.offDiag)
      (fun p : Finset ℕ × Finset ℕ => (p.1 ∩ p.2).Nonempty)
    omega
  have hmem : ∀ p ∈ D, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅ := by
    rintro ⟨A, B⟩ hp
    simp only [hD, Finset.mem_filter, Finset.mem_offDiag] at hp
    obtain ⟨⟨hA, hB, _⟩, hdis⟩ := hp
    refine ⟨hA, hB, ?_, ?_, ?_⟩
    · exact Finset.nonempty_iff_ne_empty.2 (fun h => h0 (h ▸ hA))
    · exact Finset.nonempty_iff_ne_empty.2 (fun h => h0 (h ▸ hB))
    · rw [← Finset.not_nonempty_iff_eq_empty]; exact hdis
  have hne : ∀ p ∈ D, p.1 ∪ p.2 ≠ p.1 := by
    intro p hp h
    obtain ⟨_, _, _, ⟨b, hb⟩, hdis⟩ := hmem p hp
    have hb1 : b ∈ p.1 := by rw [← h]; exact Finset.mem_union_right _ hb
    have : b ∈ p.1 ∩ p.2 := Finset.mem_inter.2 ⟨hb1, hb⟩
    rw [hdis] at this; simp at this
  let f : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (p.1, p.1 ∪ p.2)
  let g : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (p.1 ∪ p.2, p.1)
  have hfI : ∀ p ∈ D, f p ∈ I := by
    intro p hp
    obtain ⟨hA, hB, hAne, _, _⟩ := hmem p hp
    simp only [hI, f, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨hA, hU _ hA _ hB, fun h => hne p hp h.symm⟩, ?_⟩
    rw [Finset.inter_eq_left.2 Finset.subset_union_left]; exact hAne
  have hgI : ∀ p ∈ D, g p ∈ I := by
    intro p hp
    obtain ⟨hA, hB, hAne, _, _⟩ := hmem p hp
    simp only [hI, g, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨hU _ hA _ hB, hA, hne p hp⟩, ?_⟩
    rw [Finset.union_inter_cancel_left]; exact hAne
  have hfinj : Set.InjOn f D := by
    rintro ⟨A, B⟩ hp ⟨A', B'⟩ hq h
    have hp' := hmem _ hp
    have hq' := hmem _ hq
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : B = B' := by
      have e1 : (A ∪ B) \ A = B := by
        rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 (by rw [Finset.inter_comm]; exact hp'.2.2.2.2))
      have e2 : (A ∪ B') \ A = B' := by
        rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 (by rw [Finset.inter_comm]; exact hq'.2.2.2.2))
      rw [← e1, ← e2, h2]
    rw [this]
  have hginj : Set.InjOn g D := by
    rintro ⟨A, B⟩ hp ⟨A', B'⟩ hq h
    have hp' := hmem _ hp
    have hq' := hmem _ hq
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : B = B' := by
      have e1 : (A ∪ B) \ A = B := by
        rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 (by rw [Finset.inter_comm]; exact hp'.2.2.2.2))
      have e2 : (A ∪ B') \ A = B' := by
        rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 (by rw [Finset.inter_comm]; exact hq'.2.2.2.2))
      rw [← e1, ← e2, h1]
    rw [this]
  have hdisj : Disjoint (D.image f) (D.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hx'
    have hp' := hmem p hp
    have hq' := hmem q hq
    simp only [f, g, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    -- h1 : q.1 ∪ q.2 = p.1 ; h2 : q.1 = p.1 ∪ p.2
    obtain ⟨b, hb⟩ := hq'.2.2.2.1
    have hb1 : b ∈ p.1 := by rw [← h1]; exact Finset.mem_union_right _ hb
    have hb2 : b ∈ q.1 := by
      have : q.1 ⊆ p.1 := by rw [← h1]; exact Finset.subset_union_left
      have h3 : p.1 ⊆ q.1 := by rw [h2]; exact Finset.subset_union_left
      exact h3 hb1
    have : b ∈ q.1 ∩ q.2 := Finset.mem_inter.2 ⟨hb2, hb⟩
    rw [hq'.2.2.2.2] at this; simp at this
  have key : 2 * D.card ≤ I.card := by
    have h1 : (D.image f ∪ D.image g).card ≤ I.card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact hfI p hp
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact hgI p hp
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hfinj,
      Finset.card_image_of_injOn hginj] at h1
    omega
  omega

end OMA.P437709

open OMA.S_mo_437709

theorem OMA.solution : type_of% @OMA.S_mo_437709.main := by
  refine ⟨fun F hU h0 => OMA.P437709.bound F hU h0, ?_⟩
  refine ⟨{{0}, {1}, {0, 1}}, ?_, ?_, ?_, ?_⟩ <;> decide
