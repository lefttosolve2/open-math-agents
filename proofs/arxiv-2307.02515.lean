import OMAStatements.S_arxiv_2307_02515

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hbound hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have hsub : {n | ε < ‖w n - w₀‖} ≤
      {n | ε / (3 * C) < ‖x n - x₀‖} ⊔
        ({n | ε / (3 * C) < ‖y n - y₀‖} ⊔ {n | ε / (3 * C) < ‖z n - z₀‖}) := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_ofPred_eq]
    have hbn := hbound n
    have hmul : 3 * C * (ε / (3 * C)) = ε := by
      field_simp [hC.ne']
    by_contra! h
    rcases h with ⟨hxle, hyle, hzle⟩
    have hsum : ‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖ ≤ 3 * (ε / (3 * C)) := by linarith
    have hCmul : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ C * (3 * (ε / (3 * C))) :=
      mul_le_mul_of_nonneg_left hsum hC.le
    linarith
  exact I.lower hsub (I.sup_mem (hx _ hδ) (I.sup_mem (hy _ hδ) (hz _ hδ)))
