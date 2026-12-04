import OMAStatements.S_mo_369438
open OMA.S_mo_369438
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369438.main) := by
  intro h
  let d : ℤ →ₗ[ℤ] ℤ := LinearMap.id
  obtain ⟨e⟩ := h ℤ ℤ d
  have hd : d.lTensor ℤ = LinearMap.id := by
    ext
    simp [d]
  have hr : LinearMap.range (d.lTensor ℤ) = ⊤ := by
    rw [hd, LinearMap.range_id]
  let t : ℤ ⊗[ℤ] ℤ := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LinearMap.range (d.lTensor ℤ)) (e.symm t)
  have hz : (LinearMap.range (d.lTensor ℤ)).mkQ x = 0 := by
    change Submodule.Quotient.mk x = 0
    simp [Submodule.Quotient.mk_eq_zero, hr]
  have ht : t = 0 := by
    calc
      t = e (e.symm t) := (e.apply_symm_apply t).symm
      _ = 0 := by rw [← hx, hz, map_zero]
  have hone := congrArg (TensorProduct.lid ℤ ℤ) ht
  simp [t] at hone
