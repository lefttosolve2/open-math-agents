import OMAStatements.S_arxiv_2307_02515

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hbound hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have hxmem := hx (ε / (3 * C)) hδ
  have hymem := hy (ε / (3 * C)) hδ
  have hzmem := hz (ε / (3 * C)) hδ
  have hunion :
      ({n | ε / (3 * C) < ‖x n - x₀‖} ∪ {n | ε / (3 * C) < ‖y n - y₀‖}) ∪
        {n | ε / (3 * C) < ‖z n - z₀‖} ∈ I :=
    I.sup_mem (I.sup_mem hxmem hymem) hzmem
  refine I.lower ?_ hunion
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_union] at hn ⊢
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨⟨h1, h2⟩, h3⟩
  have hsum : ‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖ ≤ 3 * (ε / (3 * C)) := by linarith
  have hmul : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ C * (3 * (ε / (3 * C))) :=
    mul_le_mul_of_nonneg_left hsum hC.le
  have hcancel : C * (3 * (ε / (3 * C))) = ε := by
    have hCne : C ≠ 0 := hC.ne'
    field_simp
  have hle : ‖w n - w₀‖ ≤ ε := le_trans (hbound n) (hmul.trans_eq hcancel)
  linarith
