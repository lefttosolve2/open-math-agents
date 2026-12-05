import OMAStatements.S_arxiv_2207_03642
import Mathlib

/-!
Unfold the definitions. Continuity transfers through multiplication by σ or its inverse.
The cocycle identities are compared using the cocycle identity of σ and multiplicativity
of the automorphism `action g`; the remaining steps are pure group identities.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσc, hσm⟩ := hσ
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_arxiv_2207_03642.isCocycle, OMA.S_arxiv_2207_03642.twist]
    constructor
    · rintro ⟨hc, hm⟩
      refine ⟨hc.mul hσc, fun g h => ?_⟩
      rw [hm g h, hσm g h, map_mul]
      group
    · rintro ⟨hc, hm⟩
      refine ⟨(hc.mul hσc.inv).congr (fun g => by simp), fun g h => ?_⟩
      have hm' := hm g h
      rw [hσm g h, map_mul] at hm'
      rw [eq_mul_inv_of_mul_eq hm']
      group
  · funext g x
    simp only [OMA.S_arxiv_2207_03642.twist]
    group
