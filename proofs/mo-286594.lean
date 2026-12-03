import OMAStatements.S_mo_286594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  have hnd : ¬ Disjoint s (s.image compl) := by
    intro hd
    have h1 := Finset.card_union_of_disjoint hd
    have h2 : (s.image compl).card = s.card := Finset.card_image_of_injective _ compl_injective
    have h3 : (s ∪ s.image compl).card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
    rw [Fintype.card_finset, Fintype.card_fin] at h3
    omega
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨x, hx, hx2⟩ := hnd
  rw [Finset.mem_image] at hx2
  obtain ⟨a, ha, rfl⟩ := hx2
  exact ⟨a, ha, aᶜ, hx, fun i => by simp⟩
