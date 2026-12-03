import OMAStatements.S_mo_203469
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra h
  push Not at h
  apply hg
  constructor
  intro T u v huv
  obtain ⟨P, e1, a1, he1, h1⟩ := h T u
  obtain ⟨Q, e2, a2, he2, h2⟩ := h P (e1 ≫ v)
  have hm : (e2 ≫ a1) ≫ (f ≫ g) = a2 ≫ (f ≫ g) := by
    have h1' : e1 ≫ u ≫ g = a1 ≫ f ≫ g := by
      rw [← Category.assoc, h1, Category.assoc]
    have h2' : e2 ≫ e1 ≫ v ≫ g = a2 ≫ f ≫ g := by
      rw [← Category.assoc e1, ← Category.assoc e2, h2, Category.assoc]
    rw [Category.assoc, ← h1', huv]; simpa using h2'
  have ha := (cancel_mono (f ≫ g)).1 hm
  have key : (e2 ≫ e1) ≫ u = (e2 ≫ e1) ≫ v := by
    rw [Category.assoc, h1, ← Category.assoc, ha, Category.assoc, ← h2]
  exact (cancel_epi (e2 ≫ e1)).1 key
