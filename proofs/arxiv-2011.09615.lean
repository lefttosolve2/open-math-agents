import OMAStatements.S_arxiv_2011_09615
import Mathlib

-- Problem: arxiv-2011.09615
-- Upstream: https://arxiv.org/abs/2011.09615
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09615.main := by
  intro X _ huniq K _ r hr h0 hball ρ hρ
  have d1 : dist (r 0) (r ρ) = ρ := by rw [hr 0 ρ le_rfl hρ.le]; simp [abs_of_pos hρ]
  have d2 : dist (r 0) (r (2 * ρ)) = 2 * ρ := by
    rw [hr 0 (2 * ρ) le_rfl (by linarith)]; simp [abs_of_pos hρ]
  have d12 : dist (r ρ) (r (2 * ρ)) = ρ := by
    rw [hr ρ (2 * ρ) hρ.le (by linarith)]; rw [abs_of_nonpos (by linarith)]; ring
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxK⟩
    have e1 : dist x (r ρ) = ρ := by
      by_contra hne
      have hlt : dist x (r ρ) < ρ := lt_of_le_of_ne hx hne
      have : x ∈ Metric.ball (r ρ) ρ ∩ K := ⟨Metric.mem_ball.2 hlt, hxK⟩
      rw [hball ρ hρ] at this; exact this
    have e2 : dist x (r (2 * ρ)) = 2 * ρ := by
      apply le_antisymm
      · calc dist x (r (2 * ρ)) ≤ dist x (r ρ) + dist (r ρ) (r (2 * ρ)) := dist_triangle _ _ _
          _ = 2 * ρ := by rw [e1, d12]; ring
      · by_contra hlt
        push Not at hlt
        have : x ∈ Metric.ball (r (2 * ρ)) (2 * ρ) ∩ K := ⟨Metric.mem_ball.2 hlt, hxK⟩
        rw [hball (2 * ρ) (by linarith)] at this; exact this
    exact huniq (r ρ) (r (2 * ρ)) x (r 0) (by rw [d12]; exact hρ) (by rw [d12, e1])
      (by rw [d12, e2]) (by rw [d12, d1]) (by rw [d12, d2])
  · rintro rfl
    exact ⟨by rw [d1], h0⟩
