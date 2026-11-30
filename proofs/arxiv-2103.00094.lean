import OMAStatements.S_arxiv_2103_00094
import Mathlib

open CategoryTheory MonoidalCategory Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00094.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ _ _ U V p _ f h
  obtain ⟨h0, -, h2⟩ := h
  have KL : OMA.S_arxiv_2103_00094.leftLeg (p ≫ f) ≫ p
      = (p ▷ V) ≫ (U ◁ p) ≫ OMA.S_arxiv_2103_00094.leftLeg f := by
    simp only [OMA.S_arxiv_2103_00094.leftLeg]
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
      ← leftUnitor_naturality, ← Category.assoc (f ▷ V), ← whisker_exchange]
    simp
  have KR : OMA.S_arxiv_2103_00094.rightLeg (p ≫ f) ≫ p
      = (p ▷ V) ≫ (U ◁ p) ≫ OMA.S_arxiv_2103_00094.rightLeg f := by
    simp only [OMA.S_arxiv_2103_00094.rightLeg]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ← rightUnitor_naturality, whisker_exchange_assoc, ← Category.assoc (V ◁ p),
      whisker_exchange]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro hf; apply h0; rw [hf, Limits.comp_zero]
  · simp only [OMA.S_arxiv_2103_00094.leftLeg, OMA.S_arxiv_2103_00094.rightLeg]
    rw [Category.assoc, ← leftUnitor_naturality, Category.assoc,
      ← rightUnitor_naturality]
    simp only [← Category.assoc]
    rw [← whisker_exchange, unitors_equal]
  · intro Y a ha
    have hpa : OMA.S_arxiv_2103_00094.leftLeg (p ≫ f) ≫ (p ≫ a)
        = OMA.S_arxiv_2103_00094.rightLeg (p ≫ f) ≫ (p ≫ a) := by
      rw [← Category.assoc, KL, ← Category.assoc (OMA.S_arxiv_2103_00094.rightLeg _), KR]
      simp only [Category.assoc, ha]
    obtain ⟨b, hb, hu⟩ := h2 (p ≫ a) hpa
    refine ⟨b, ?_, ?_⟩
    · show f ≫ b = a
      rw [← cancel_epi p, ← Category.assoc]; exact hb
    · intro b' hb'
      apply hu
      show (p ≫ f) ≫ b' = p ≫ a
      rw [Category.assoc, hb']
