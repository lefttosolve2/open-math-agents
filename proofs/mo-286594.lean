import OMAStatements.S_mo_286594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s h
  by_contra hcon
  have hdisj : Disjoint s (s.image compl) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
    exact hcon ⟨a, ha, aᶜ, hb, fun i => by simp⟩
  have hc : (s ∪ s.image compl).card = s.card + s.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective]
  have hle : (s ∪ s.image compl).card ≤ 2 ^ n := by
    calc (s ∪ s.image compl).card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  omega
