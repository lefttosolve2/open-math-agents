import OMAStatements.S_mo_351377

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro h z hz k hk
    obtain ⟨w, hw, a, ha⟩ := h z hz
    have hw1 : w (1 : H) = 0 := by
      have e := hw 1 1
      simp only [MonoidHom.id_apply, mul_one, one_smul] at e
      have hcancel : w 1 + (0 : M) = w 1 + w 1 := by rw [add_zero]; exact e
      exact (add_left_cancel hcancel).symm
    have hzk := ha k
    rw [hk] at hzk
    rw [hzk, hw1]
    simp
  · intro h z hz
    have wf : ∀ g g', π g = π g' → z g = z g' := by
      intro g g' heq
      have hk : π (g⁻¹ * g') = 1 := by
        rw [map_mul, map_inv, heq, inv_mul_cancel]
      have hzk : z (g⁻¹ * g') = 0 := h z hz _ hk
      have key : z (g * (g⁻¹ * g')) = z g := by
        rw [hz g (g⁻¹ * g'), hzk, smul_zero, add_zero]
      rw [mul_inv_cancel_left] at key
      exact key.symm
    let f : H → G := fun h => Classical.choose (hπ h)
    have hf : ∀ h, π (f h) = h := fun h => Classical.choose_spec (hπ h)
    refine ⟨fun h => z (f h), ?_, 0, ?_⟩
    · intro g g'
      have e1 : π (f g * f g') = g * g' := by rw [map_mul, hf, hf]
      have e2 : z (f (g*g')) = z (f g * f g') := wf _ _ (by rw [hf, e1])
      show z (f (g * g')) = z (f g) + g • z (f g')
      rw [e2, hz (f g) (f g'), hf]
    · intro g
      have := wf g (f (π g)) (by rw [hf])
      rw [this]
      simp only [smul_zero, sub_zero, add_zero]
