import OMAStatements.S_arxiv_2011_09615
import Mathlib

/-!
r 0 lies in K at distance ρ from r ρ. Conversely, a point k of K in the closed ball is at distance
exactly ρ from r ρ (the open ball misses K), and at distance exactly 2ρ from r (2ρ) (the open ball
of radius 2ρ misses K, and the triangle inequality through r ρ). So k and r 0 have the same
distances to a = r ρ and b = r (2ρ), and the uniqueness hypothesis gives k = r 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09615.main := by
  intro X _ huniq K _ r hr h0 hball ρ hρ
  have hd : dist (r ρ) (r (2 * ρ)) = ρ := by
    rw [hr ρ (2 * ρ) hρ.le (by linarith), show ρ - 2 * ρ = -ρ by ring, abs_neg, abs_of_pos hρ]
  have hd0 : dist (r 0) (r ρ) = ρ := by
    rw [hr 0 ρ le_rfl hρ.le, zero_sub, abs_neg, abs_of_pos hρ]
  have hd02 : dist (r 0) (r (2 * ρ)) = 2 * ρ := by
    rw [hr 0 (2 * ρ) le_rfl (by linarith), zero_sub, abs_neg, abs_of_pos (by linarith)]
  ext k
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk, hkK⟩
    have hge : ρ ≤ dist k (r ρ) := by
      by_contra hlt
      rw [not_le] at hlt
      have hm : k ∈ Metric.ball (r ρ) ρ ∩ K := ⟨hlt, hkK⟩
      rw [hball ρ hρ] at hm
      exact hm
    have hge2 : 2 * ρ ≤ dist k (r (2 * ρ)) := by
      by_contra hlt
      rw [not_le] at hlt
      have hm : k ∈ Metric.ball (r (2 * ρ)) (2 * ρ) ∩ K := ⟨hlt, hkK⟩
      rw [hball (2 * ρ) (by linarith)] at hm
      exact hm
    have htri := dist_triangle k (r ρ) (r (2 * ρ))
    have he1 : dist k (r ρ) = ρ := le_antisymm hk hge
    have he2 : dist k (r (2 * ρ)) = 2 * ρ := by linarith
    refine (huniq (r ρ) (r (2 * ρ)) (r 0) k (by rw [hd]; exact hρ) ?_ ?_ ?_ ?_).symm
    · rw [hd0, hd]
    · rw [hd02, hd]
    · rw [he1, hd]
    · rw [he2, hd]
  · rintro rfl
    exact ⟨hd0.le, h0⟩
