import OMAStatements.S_arxiv_2606_12482
import Mathlib

/-!
Apply the two homomorphisms to each of the four cocycle identities. They preserve products and
units, the first one intertwines the boundary maps and the second one intertwines the actions,
so every identity is carried to the corresponding identity for the image data.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hb ha hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    have e : g i i ⟨x, hi, hi⟩ = 1 := h1 i x hi
    have e' : F₀ (g i i ⟨x, hi, hi⟩) = 1 := by rw [e, map_one]
    exact e'
  · intro i j k x hi hj hk
    have e : M.boundary (h i j k ⟨x, ⟨hi, hj⟩, hk⟩) * g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ =
        g i k ⟨x, hi, hk⟩ := h2 i j k x hi hj hk
    have e' : M'.boundary (F₁ (h i j k ⟨x, ⟨hi, hj⟩, hk⟩)) * F₀ (g i j ⟨x, hi, hj⟩) *
        F₀ (g j k ⟨x, hj, hk⟩) = F₀ (g i k ⟨x, hi, hk⟩) := by
      rw [← hb, ← map_mul, ← map_mul, e]
    exact e'
  · intro i j x hi hj
    obtain ⟨e1, e2⟩ := h3 i j x hi hj
    have e1' : h i j j ⟨x, ⟨hi, hj⟩, hj⟩ = 1 := e1
    have e2' : h j j i ⟨x, ⟨hj, hj⟩, hi⟩ = 1 := e2
    have f1 : F₁ (h i j j ⟨x, ⟨hi, hj⟩, hj⟩) = 1 := by rw [e1', map_one]
    have f2 : F₁ (h j j i ⟨x, ⟨hj, hj⟩, hi⟩) = 1 := by rw [e2', map_one]
    exact ⟨f1, f2⟩
  · intro i j k l x hi hj hk hl
    have e : h i j k ⟨x, ⟨hi, hj⟩, hk⟩ * h i k l ⟨x, ⟨hi, hk⟩, hl⟩ =
        h i j l ⟨x, ⟨hi, hj⟩, hl⟩ *
          M.action (g i j ⟨x, hi, hj⟩) (h j k l ⟨x, ⟨hj, hk⟩, hl⟩) :=
      h4 i j k l x hi hj hk hl
    have e' : F₁ (h i j k ⟨x, ⟨hi, hj⟩, hk⟩) * F₁ (h i k l ⟨x, ⟨hi, hk⟩, hl⟩) =
        F₁ (h i j l ⟨x, ⟨hi, hj⟩, hl⟩) *
          M'.action (F₀ (g i j ⟨x, hi, hj⟩)) (F₁ (h j k l ⟨x, ⟨hj, hk⟩, hl⟩)) := by
      rw [← ha, ← map_mul, ← map_mul, e]
    exact e'
