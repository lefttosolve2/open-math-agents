import OMAStatements.S_arxiv_2308_02649

open OMA.S_arxiv_2308_02649

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  let μ (j : Fin (2*n)) : ℤ := j.val
  have hμ : μ ∈ X0 n := by
    refine ⟨(2*n : ℕ) - 1, ?_⟩
    intro j _
    have hj := j.isLt
    simp only [μ, Fin.val_rev]
    omega
  obtain ⟨w, hw⟩ := hσ μ hμ
  have hpair (j : Fin (2*n)) : ((σ j).val : ℤ) + ((σ (Fin.rev j)).val : ℤ) = w := by
    by_cases hj : j.val < n
    · exact hw j hj
    · have hr : (Fin.rev j).val < n := by simp only [Fin.val_rev]; omega
      simpa [act, μ, add_comm] using hw (Fin.rev j) hr
  let j0 : Fin (2*n) := ⟨0, by omega⟩
  let jmax : Fin (2*n) := ⟨2*n-1, by omega⟩
  have h0 := hpair (σ.symm j0)
  have hmax := hpair (σ.symm jmax)
  have hle := (σ (Fin.rev (σ.symm j0))).isLt
  have hi' := hpair i
  simp only [σ.apply_symm_apply, j0, jmax, Int.natCast_zero, zero_add, Fin.val_mk] at h0 hmax
  omega
