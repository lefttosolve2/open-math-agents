import OMAStatements.S_mo_435674

open OMA.S_mo_435674

theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  intro n hn ⟨x, y⟩
  refine ⟨(x / n, y), ?_, ?_⟩
  · simp only [tile, Set.mem_setOf_eq, Prod.snd, Prod.fst, true_and]
    refine ⟨x % n, Int.emod_nonneg _ (ne_of_gt hn), ?_, ?_⟩
    · simpa [abs_of_pos hn] using Int.emod_lt_abs x (ne_of_gt hn)
    · have h := Int.emod_add_mul_ediv x n
      omega
  · rintro ⟨k, j⟩ h
    simp only [tile, Set.mem_setOf_eq, Prod.snd, Prod.fst] at h
    obtain ⟨hj, r, hr0, hrn, hx⟩ := h
    have hdiv : x / n = k := by
      apply ((Int.ediv_emod_unique'' (a := x) (b := n) (r := r) (q := k) (ne_of_gt hn)).2 ?_).1
      refine ⟨?_, hr0, ?_⟩
      · omega
      · simpa [abs_of_pos hn] using hrn
    exact Prod.ext hdiv.symm hj.symm