import OMAStatements.S_mo_227954

 theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have h : ∀ t : Fin n, ∃ u : Fin (k+1), ∀ v, g t u ≤ g t v := by
    intro t
    obtain ⟨u, hu, hm⟩ := Finset.exists_min_image Finset.univ (g t) Finset.univ_nonempty
    exact ⟨u, fun v => hm v (Finset.mem_univ v)⟩
  choose u hu using h
  refine ⟨u, hu, ?_⟩
  intro v
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)