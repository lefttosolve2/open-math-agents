import OMAStatements.S_arxiv_2606_12482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by

  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hb ha hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    exact (congrArg F₀ (h1 i x hi)).trans (map_one F₀)
  · intro i j k x hi hj hk
    have e := congrArg F₀ (h2 i j k x hi hj hk)
    beta_reduce at e
    rw [map_mul, map_mul, hb] at e
    exact e
  · intro i j x hi hj
    obtain ⟨a, b⟩ := h3 i j x hi hj
    exact ⟨(congrArg F₁ a).trans (map_one F₁), (congrArg F₁ b).trans (map_one F₁)⟩
  · intro i j k l x hi hj hk hl
    have e := congrArg F₁ (h4 i j k l x hi hj hk hl)
    beta_reduce at e
    rw [map_mul, map_mul, ha] at e
    exact e
