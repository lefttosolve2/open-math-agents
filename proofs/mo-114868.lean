import OMAStatements.S_mo_114868

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η hη
  let K : Set X := {x | ∀ y, p y = 0 → η ≤ dist x y}
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ (y : X) (_ : p y = 0), {x | η ≤ dist x y} := by
      ext x
      simp [K]
    rw [hEq]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK_compact : IsCompact K := hK_closed.isCompact
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun x => ‖p x‖) K := hp.norm.continuousOn
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn hne hcont
    have hpos : 0 < ‖p x₀‖ := by
      rw [norm_pos_iff]
      intro hzero
      have hle := hx₀K x₀ hzero
      rw [dist_self] at hle
      linarith
    refine ⟨‖p x₀‖, hpos, fun q _ hdist x hqx => ?_⟩
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hxK : x ∈ K := hno
    have hle : ‖p x₀‖ ≤ ‖p x‖ := hx₀min hxK
    have hlt : ‖p x‖ < ‖p x₀‖ := by
      have hd := hdist x
      rw [hqx, dist_zero_left] at hd
      exact hd
    linarith
  · refine ⟨1, one_pos, fun q _ _ x _ => ?_⟩
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    exact hne ⟨x, hno⟩
