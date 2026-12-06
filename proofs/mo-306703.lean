import OMAStatements.S_mo_306703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C hC
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_not_collinear_set]; exact hC
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hind⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hrange : Set.range s.points = {A, B, C} := by
    ext x; simp only [s, Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]; simp [eq_comm]
  obtain ⟨⟨_, h1⟩, h2⟩ := s.circumsphere_unique_dist_eq
  refine ⟨s.circumsphere, ?_, ?_⟩
  · rw [hrange] at h1
    refine ⟨h1 (by simp), h1 (by simp), h1 (by simp)⟩
  · rintro S ⟨hA, hB, hC'⟩
    apply h2
    refine ⟨by rw [hspan]; exact AffineSubspace.mem_top _ _ _, ?_⟩
    rw [hrange]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
