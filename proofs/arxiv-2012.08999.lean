import OMAStatements.S_arxiv_2012_08999

open OMA.S_arxiv_2012_08999

namespace OMA.P_arxiv_2012_08999
end OMA.P_arxiv_2012_08999

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro X J _ n center radius layer _ h i x hx
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx ⊢
  obtain ⟨j, hij, hxj⟩ := hx
  rcases eq_or_lt_of_le hij with he | hlt
  · refine ⟨j, he.symm, ?_⟩
    have := dist_nonneg (x := x) (y := center j)
    linarith
  · obtain ⟨k, hk, hr, y, hy1, hy2⟩ := h.2 i j hlt
    rw [Metric.mem_ball] at hy1 hy2
    refine ⟨k, hk, ?_⟩
    have t1 := dist_triangle x (center j) (center k)
    have t2 := dist_triangle (center j) y (center k)
    rw [dist_comm (center j) y] at t2
    linarith
