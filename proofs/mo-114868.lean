import OMAStatements.S_mo_114868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η hη
  -- the points that stay at distance at least `η` from every zero of `p`
  have hKc : IsClosed {x : X | ∀ y, p y = 0 → η ≤ dist x y} := by
    have hK' : {x : X | ∀ y, p y = 0 → η ≤ dist x y} =
        ⋂ y ∈ {y : X | p y = 0}, {x : X | η ≤ dist x y} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [hK']
    exact isClosed_biInter fun y _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have key : ∀ δ : ℝ, 0 < δ → (∀ x ∈ {x : X | ∀ y, p y = 0 → η ≤ dist x y}, δ ≤ ‖p x‖) →
      ∃ δ > 0, ∀ q : X → ℂ, Continuous q → (∀ x, dist (q x) (p x) < δ) →
        ∀ x, q x = 0 → ∃ y, p y = 0 ∧ dist x y < η := by
    intro δ hδ hK
    refine ⟨δ, hδ, fun q _ hq x hx => ?_⟩
    by_contra hcon
    push_neg at hcon
    have h1 := hK x hcon
    have h2 := hq x
    rw [hx, dist_zero_left] at h2
    linarith
  rcases Set.eq_empty_or_nonempty {x : X | ∀ y, p y = 0 → η ≤ dist x y} with hK | hK
  · refine key 1 one_pos ?_
    intro x hx
    rw [hK] at hx
    exact False.elim hx
  · obtain ⟨x0, hx0, hmin⟩ := hKc.isCompact.exists_isMinOn hK hp.norm.continuousOn
    have hpos : 0 < ‖p x0‖ := by
      rw [norm_pos_iff]
      intro h0
      have h := hx0 x0 h0
      rw [dist_self] at h
      linarith
    exact key ‖p x0‖ hpos (fun x hx => isMinOn_iff.mp hmin x hx)
