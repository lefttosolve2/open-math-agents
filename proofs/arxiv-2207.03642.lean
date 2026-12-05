import OMAStatements.S_arxiv_2207_03642
import Mathlib

open OMA.S_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  constructor
  · constructor
    · rintro ⟨hc, ht⟩
      refine ⟨hc.mul hσ.1, ?_⟩
      intro g h
      dsimp only
      rw [ht g h, hσ.2 g h]
      simp only [twist, map_mul]
      group
    · rintro ⟨hc, ht⟩
      constructor
      · have hh := hc.mul hσ.1.inv
        change Continuous (fun g => (τ g * σ g) * (σ g)⁻¹) at hh
        simpa only [mul_inv_cancel_right] using hh
      · intro g h
        have hh := ht g h
        dsimp only at hh
        rw [hσ.2 g h, map_mul] at hh
        apply mul_right_cancel (b := σ g * (action g) (σ h))
        rw [hh]
        dsimp only [twist]
        group
  · funext g x
    dsimp only [twist]
    group
