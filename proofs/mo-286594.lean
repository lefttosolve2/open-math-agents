import OMAStatements.S_mo_286594
import Mathlib

-- Pigeonhole: s and its image under complement have the same size, and together exceed
-- the 2^n subsets of Fin n, so they meet: some a in s is the complement of some b in s.

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  have hcard : (s.image (fun a => aᶜ)).card = s.card :=
    Finset.card_image_of_injective s compl_injective
  have hnd : ¬ Disjoint s (s.image (fun a => aᶜ)) := by
    intro hd
    have h1 : (s ∪ s.image (fun a => aᶜ)).card = s.card + s.card := by
      rw [Finset.card_union_of_disjoint hd, hcard]
    have h2 : (s ∪ s.image (fun a => aᶜ)).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h2
    omega
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨a, ha, ha'⟩ := hnd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
  exact ⟨bᶜ, ha, b, hb, fun i => Finset.mem_compl⟩
