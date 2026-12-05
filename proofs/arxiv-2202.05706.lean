import OMAStatements.S_arxiv_2202_05706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  refine ⟨⟨⟨w, ?_⟩, fun v => rfl⟩, ?_⟩
  · intro a b
    simp only [OMA.S_arxiv_2202_05706.inversionGraph, OMA.S_arxiv_2202_05706.compatibility,
      Equiv.symm_apply_apply]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by omega, h1⟩
      · right; exact ⟨by omega, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨h2, by omega⟩
      · right; exact ⟨h2, by omega⟩
  · intro root parent hlv hroot hpar hreach
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨u, v⟩
    simp only
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h3, ?_, h4⟩
      rcases h5 with h5 | ⟨h5, h6⟩
      · exact h5
      · have hvu : v = u := w.injective h5
        rw [hvu] at h6
        exact absurd h6 (lt_irrefl _)
    · rintro ⟨h1, h3, h5, h4⟩
      refine ⟨h1, ?_, h3, h4, Or.inl h5⟩
      intro hv
      obtain ⟨k, hk, hk2⟩ := h3
      apply h1
      rw [← hk2, hv]
      exact Function.iterate_fixed hroot k
