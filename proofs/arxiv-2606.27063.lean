import OMAStatements.S_arxiv_2606_27063
import Mathlib

open OMA.S_arxiv_2606_27063
universe u

theorem lin_eq (k : Type u) [Field k] (f : k →ₗ[k] k) : f = f 1 • LinearMap.id := by
  ext; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_27063.main := by
  intro k _ r _
  constructor
  · intro l f₁ f₂ f₃ ⟨ha, hb⟩
    have h1 := ha l
    have h2 := hb l
    simp only [X, if_pos rfl, ↓reduceIte, LinearMap.comp_id, LinearMap.id_comp] at h1 h2
    refine ⟨f₁ 1, lin_eq k f₁, ?_, ?_⟩
    · rw [h1]; exact lin_eq k f₁
    · rw [h2, h1]; exact lin_eq k f₁
  · intro l m hlm f₁ f₂ f₃ ⟨ha, hb⟩
    have h1 := ha l
    have h2 := ha m
    have h3 := hb l
    simp only [X, if_pos rfl, ↓reduceIte, if_neg hlm, if_neg (Ne.symm hlm), LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_zero, LinearMap.zero_comp] at h1 h2 h3
    exact ⟨h2.symm, h1, h3⟩
