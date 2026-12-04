import OMAStatements.S_arxiv_2404_11393
import Mathlib

open OMA.S_arxiv_2404_11393

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hconv T hT hpair
  refine ⟨hT, ?_⟩
  by_cases hsub : (↑T : Set V) ⊆ Ω
  · exact Or.inl hsub
  · right
    obtain ⟨v, hvT, hvΩ⟩ := Set.not_subset.mp hsub
    have hadj : ∀ w ∈ (↑T : Set V), w ≠ v → G.Adj v w := by
      intro w hw hwv
      rcases hpair hvT hw (Ne.symm hwv) with h | h
      · exact h
      · exact absurd h.1 hvΩ
    intro x hx y hy hxy
    rcases hpair hx hy hxy with h | h
    · exact h
    · by_contra hn
      have hxv : x ≠ v := fun e => hvΩ (e ▸ h.1)
      have hyv : y ≠ v := fun e => hvΩ (e ▸ h.2)
      exact hvΩ (hconv h.1 h.2 hxy (hadj x hx hxv).symm (hadj y hy hyv) hn)
