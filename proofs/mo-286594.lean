import OMAStatements.S_mo_286594
import Mathlib

open scoped BigOperators

lemma complement_involutive {n : ℕ} (a : Finset (Fin n)) : Finset.univ \ (Finset.univ \ a) = a := by
  ext i
  simp

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s h
  let f : Finset (Fin n) → Finset (Fin n) := fun a => Finset.univ \ a
  have hf : Function.Injective f := by
    intro a b e
    simpa [f, complement_involutive] using congrArg f e
  by_contra hn
  have hd : Disjoint s (s.image f) := by
    rw [Finset.disjoint_left]
    intro a ha he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    exact hn ⟨b,hb,f b,ha,fun i => by simp [f]⟩
  have hl := Finset.card_le_card (Finset.subset_univ (s ∪ s.image f))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hf] at hl
  simp at hl
  omega
