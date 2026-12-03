import OMAStatements.S_arxiv_2012_08999

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro X J _ n center radius layer _ h i x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨hle, hj⟩ := mem_iUnion.mp hj
  have hj' : dist x (center j) < radius j := hj
  rcases eq_or_lt_of_le hle with he | hlt
  · refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨he.symm, ?_⟩⟩
    exact mem_ball.mpr (by linarith [dist_nonneg (x := x) (y := center j)])
  · obtain ⟨k, hk, hr, ⟨z, hzj, hzk⟩⟩ := h.2 i j hlt
    have ht₁ := dist_triangle x (center j) (center k)
    have ht₂ := dist_triangle (center j) z (center k)
    have h₁ := mem_ball.mp hzj
    have h₂ := mem_ball.mp hzk
    rw [dist_comm z (center j)] at h₁
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_ball.mpr ?_⟩⟩
    linarith
