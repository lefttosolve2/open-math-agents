import OMAStatements.S_mo_114868

open Set

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η hη
  let K : Set X := {x | ∀ y, p y = 0 → η ≤ dist x y}
  have hK : IsClosed K := by
    have he : K = ⋂ y : {y : X // p y = 0}, {x | η ≤ dist x (y : X)} := by
      ext x
      simp only [K, mem_setOf_eq, mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have nozero (x : X) (hx : x ∈ K) : p x ≠ 0 := by
    intro hz
    have h := hx x hz
    rw [dist_self] at h
    exact hη.not_ge h
  have hbound : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ ‖p x‖ := by
    by_cases h : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.isCompact.exists_isMinOn h hp.norm.continuousOn
      exact ⟨‖p x‖, norm_pos_iff.mpr (nozero x hx), fun _ hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨δ, hδ, hbd⟩ := hbound
  refine ⟨δ, hδ, fun q _ hq x hx => ?_⟩
  by_contra hn
  have hxK : x ∈ K := fun y hy =>
    le_of_not_gt (fun hlt => hn ⟨y, hy, hlt⟩)
  have hsmall := hq x
  rw [hx, dist_zero_left] at hsmall
  exact (hbd x hxK).not_gt hsmall
