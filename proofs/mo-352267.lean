import OMAStatements.S_mo_352267
import Mathlib

-- Problem: mo-352267
-- Upstream: https://mathoverflow.net/questions/352267
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_352267.main := by
  intro d S hS
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hS
  have hpos := hne.card_pos
  have h1 : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ≤ S.card - 1 := by
    have := finrank_vectorSpan_image_finset_le ℝ (id : EuclideanSpace ℝ (Fin d) → _) S
      (n := S.card - 1) (by omega)
    rwa [Finset.image_id] at this
  rw [← direction_affineSpan, hS, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at h1
  omega
