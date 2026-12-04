import OMAStatements.S_mo_351377

open OMA.S_mo_351377 Function

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro h z hz k hk
    obtain ⟨w, hw, a, ha⟩ := h z hz
    have hw' := hw 1 1
    simp only [one_mul, MonoidHom.id_apply, one_smul] at hw'
    have h₁ : w 1 = 0 := by
      have he : w 1 + 0 = w 1 + w 1 := by simpa using hw'
      exact (add_left_cancel he).symm
    simpa [hk, h₁] using ha k
  · intro h z hz
    let s := surjInv hπ
    have hs : ∀ x, π (s x) = x := rightInverse_surjInv hπ
    have he (g g' : G) (hg : π g = π g') : z g = z g' := by
      have hk : π (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, hg, inv_mul_cancel]
      have hh := hz g (g⁻¹ * g')
      rwa [mul_inv_cancel_left, h z hz _ hk, smul_zero, add_zero, eq_comm] at hh
    refine ⟨z ∘ s, ?_, 0, ?_⟩
    · intro x y
      change z (s (x * y)) = z (s x) + x • z (s y)
      calc
        _ = z (s x * s y) := he _ _ (by rw [map_mul, hs, hs, hs])
        _ = _ := by rw [hz, hs]
    · intro g
      simpa only [smul_zero, sub_zero, add_zero, comp_apply] using he g (s (π g)) (hs _).symm
