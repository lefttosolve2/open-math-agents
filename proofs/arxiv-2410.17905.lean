import OMAStatements.S_arxiv_2410_17905
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c h
      unfold OMA.S_arxiv_2410_17905.circOfLt at h ⊢
      grind
    · intro a b c h
      unfold OMA.S_arxiv_2410_17905.circOfLt at h ⊢
      grind
    · intro a b c d h1 h2
      unfold OMA.S_arxiv_2410_17905.circOfLt at h1 h2 ⊢
      grind
    · intro a b c hab hbc hac
      unfold OMA.S_arxiv_2410_17905.circOfLt
      grind
  · intro X R hR z
    obtain ⟨c1, c2, c3, c4⟩ := hR
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a
      unfold OMA.S_arxiv_2410_17905.cutLt
      grind
    · intro a b c
      unfold OMA.S_arxiv_2410_17905.cutLt
      grind
    · intro a b
      unfold OMA.S_arxiv_2410_17905.cutLt
      grind
    · intro x hx
      unfold OMA.S_arxiv_2410_17905.cutLt
      grind
    · intro x y w
      unfold OMA.S_arxiv_2410_17905.circOfLt OMA.S_arxiv_2410_17905.cutLt
      grind
    · intro c d hd hcz x
      unfold OMA.S_arxiv_2410_17905.cutLt
      grind
