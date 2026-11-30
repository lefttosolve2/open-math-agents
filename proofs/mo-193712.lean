import OMAStatements.S_mo_193712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193712.main := by
  intro n G H j h
  classical
  calc (G.image fun g => g j).card ≤ (H.image fun g => g j).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k, hk, hkj⟩ := h g hg
        exact Finset.mem_image.mpr ⟨k, hk, hkj⟩
    _ ≤ H.card := Finset.card_image_le
