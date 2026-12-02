import OMAStatements.S_mo_333367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have h1 := h 1 zero_lt_one (fun _ => 1) (fun _ => Or.inl rfl)
  have htrig : ∀ θ : ℝ, OMA.S_mo_333367.trig 1 (fun _ => 1) θ = 1 := by
    intro θ
    unfold OMA.S_mo_333367.trig
    simp
  have hl4 : OMA.S_mo_333367.l4norm 1 (fun _ => 1) = 1 := by
    unfold OMA.S_mo_333367.l4norm
    simp_rw [htrig]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp [hpi]
  rw [hl4] at h1
  linarith
