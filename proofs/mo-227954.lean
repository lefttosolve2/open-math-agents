import OMAStatements.S_mo_227954

theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have hmin : ∀ t : Fin n, ∃ u : Fin (k + 1), ∀ v : Fin (k + 1), g t u ≤ g t v := fun t => by
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (g t) Finset.univ_nonempty
    exact ⟨u, fun v => hu v (Finset.mem_univ v)⟩
  choose u hu using hmin
  refine ⟨u, hu, fun v => ?_⟩
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)
