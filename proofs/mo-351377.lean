import OMAStatements.S_mo_351377

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro hinf z hz k hk
    obtain ⟨w, hw, a, ha⟩ := hinf z hz
    have hw1 : w 1 = 0 := by
      have h11 := hw 1 1
      simp only [mul_one, MonoidHom.id_apply, one_smul] at h11
      exact left_eq_add.mp h11
    have hzk := ha k
    rw [hk, hw1, one_smul, sub_self, zero_add] at hzk
    exact hzk
  · intro hker z hz
    have hinv : ∀ g k : G, π g = π k → z g = z k := by
      intro g k hgk
      have hker1 : π (g⁻¹ * k) = 1 := by
        rw [map_mul, map_inv, hgk, inv_mul_cancel]
      have hz0 : z (g⁻¹ * k) = 0 := hker z hz (g⁻¹ * k) hker1
      have hmul : z k = z (g * (g⁻¹ * k)) := by simp
      rw [hmul, hz g (g⁻¹ * k), hz0, smul_zero, add_zero]
    let s : H → G := Function.surjInv hπ
    have hs : ∀ h : H, π (s h) = h := fun h => Function.surjInv_eq hπ h
    let w : H → M := fun h => z (s h)
    refine ⟨w, fun h₁ h₂ => ?_, 0, fun g => ?_⟩
    · have hpi : π (s (h₁ * h₂)) = π (s h₁ * s h₂) := by
        rw [map_mul, hs, hs, hs]
      rw [show w (h₁ * h₂) = z (s (h₁ * h₂)) from rfl, hinv _ _ hpi, hz (s h₁) (s h₂), hs]
      rfl
    · rw [smul_zero, sub_self, add_zero]
      exact hinv g (s (π g)) (hs (π g)).symm
