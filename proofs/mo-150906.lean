import OMAStatements.S_mo_150906

theorem OMA.localMaximaCard_le' {N : ℕ} (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) :
    OMA.S_mo_150906.localMaximaCard G σ ≤ N := by
  unfold OMA.S_mo_150906.localMaximaCard OMA.S_mo_150906.localMaximaValues
  exact (Finset.card_image_le).trans (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨1, one_pos, fun N G _ => ?_⟩
  unfold OMA.S_mo_150906.expectedLocalMaxima
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  have h : ∑ σ : Equiv.Perm (Fin N), (OMA.S_mo_150906.localMaximaCard G σ : ℝ)
      ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) := by
    apply Finset.sum_le_sum
    intro σ _
    exact_mod_cast OMA.localMaximaCard_le' G σ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith
