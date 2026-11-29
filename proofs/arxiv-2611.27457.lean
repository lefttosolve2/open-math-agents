import OMAStatements.S_arxiv_2611_27457
import Mathlib

open OMA.S_arxiv_2611_27457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27457.main := by
  intro M _ x X hX
  constructor
  · intro h
    have img : ∀ Y ⊆ X, (fun t => x*t) '' Y = Y := by
      intro Y hY
      ext u; constructor
      · rintro ⟨t, ht, rfl⟩; simp only; rw [h t (hY ht)]; exact ht
      · intro hu; exact ⟨u, hu, h u (hY hu)⟩
    refine ⟨by rw [img X le_rfl, Set.union_self], fun Y _ hY => ?_⟩
    have hYX : Y ⊆ X := fun u hu => hY ▸ Or.inl hu
    rw [img Y hYX, Set.union_self] at hY
    exact hY
  · rintro ⟨h1, h2⟩ t ht
    by_contra hne
    have hxt : x * t ∈ X := h1 ▸ Or.inr ⟨t, ht, rfl⟩
    have key := h2 (X \ {x * t}) ⟨t, ht, fun e => hne e.symm⟩ ?_
    · have : x * t ∈ X \ {x * t} := by rw [key]; exact hxt
      exact this.2 rfl
    · ext u; constructor
      · rintro (hu | ⟨w, hw, rfl⟩)
        · exact hu.1
        · exact h1 ▸ Or.inr ⟨w, hw.1, rfl⟩
      · intro hu
        by_cases e : u = x * t
        · right; exact ⟨t, ⟨ht, fun e' => hne e'.symm⟩, e.symm⟩
        · left; exact ⟨hu, e⟩
