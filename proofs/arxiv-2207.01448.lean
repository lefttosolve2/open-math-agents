import OMAStatements.S_arxiv_2207_01448
import Mathlib

open OMA.S_arxiv_2207_01448

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448.main := by
  intro a hBEW k hk S hScard hCand
  rcases hBEW with ⟨_, _, hinj, hpos, _, hmin⟩
  by_contra hne
  push Not at hne
  have himg : S.image a ⊆ Finset.Ico 1 k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiS, rfl⟩
    rw [Finset.mem_Ico]
    refine ⟨hpos i, ?_⟩
    have hle : a i ≤ k := hmin i k (hCand i hiS) (fun j _ => hne j)
    exact lt_of_le_of_ne hle (hne i)
  have hle1 : S.card ≤ (Finset.Ico 1 k).card := by
    rw [← Finset.card_image_of_injective S hinj]
    exact Finset.card_le_card himg
  rw [Nat.card_Ico] at hle1
  omega
