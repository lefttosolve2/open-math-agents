import OMAStatements.S_arxiv_2410_17905
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c h
      simp only [OMA.S_arxiv_2410_17905.circOfLt] at *
      tauto
    · intro a b c h
      simp only [OMA.S_arxiv_2410_17905.circOfLt] at *
      grind
    · intro a b c d h1 h2
      simp only [OMA.S_arxiv_2410_17905.circOfLt] at *
      grind
    · intro a b c h1 h2 h3
      simp only [OMA.S_arxiv_2410_17905.circOfLt] at *
      grind
  · intro X R hR z
    obtain ⟨hc, ha, ht, htot⟩ := hR
    have n1 : ∀ a b, ¬ R a a b := fun a b h => ha a a b h h
    have n2 : ∀ a b, ¬ R a b b := fun a b h => n1 b a (hc a b b h)
    have n3 : ∀ a b, ¬ R a b a := fun a b h => n2 b a (hc a b a h)
    have key : ∀ a b c, R z a b → R z b c → R a b c := by
      intro a b c h1 h2
      exact hc _ _ _ (hc _ _ _ (ht b c z a (hc _ _ _ h2) (hc _ _ _ (hc _ _ _ h1))))
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a
      simp only [OMA.S_arxiv_2410_17905.cutLt]
      grind
    · intro a b c
      simp only [OMA.S_arxiv_2410_17905.cutLt]
      grind
    · intro a b
      simp only [OMA.S_arxiv_2410_17905.cutLt]
      grind
    · intro x hx
      simp only [OMA.S_arxiv_2410_17905.cutLt]
      grind
    · intro x y w
      simp only [OMA.S_arxiv_2410_17905.circOfLt, OMA.S_arxiv_2410_17905.cutLt]
      grind
    · intro c d hd hcd x
      simp only [OMA.S_arxiv_2410_17905.cutLt]
      grind
