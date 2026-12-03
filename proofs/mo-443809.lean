import OMAStatements.S_mo_443809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1] with hA
  have hAu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [hA, Matrix.det_diagonal, Fin.prod_univ_two]
  obtain ⟨c, hc⟩ := h 2 A hAu
  have hdet : ∀ μ : ℂ, (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - (1 - c • A)).det =
      (μ - 1 + c) * (μ - 1 - c) := by
    intro μ
    rw [Matrix.det_fin_two]
    simp [hA, Matrix.algebraMap_eq_diagonal, Matrix.one_apply]
    ring
  have mem : ∀ μ : ℂ, (μ - 1 + c) * (μ - 1 - c) = 0 → μ ∈ spectrum ℂ (1 - c • A) := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hdet, hμ]
    exact not_isUnit_zero
  have h1 := hc (1 - c) (mem _ (by ring))
  have h2 := hc (1 + c) (mem _ (by ring))
  have h3 : ‖(2 : ℂ)‖ < 2 := by
    calc ‖(2 : ℂ)‖ = ‖(1 - c) + (1 + c)‖ := by ring_nf
      _ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
      _ < 2 := by linarith
  norm_num at h3
