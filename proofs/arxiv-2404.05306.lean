import OMAStatements.S_arxiv_2404_05306

open OMA.S_arxiv_2404_05306

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  intro n k m E _ _ i j K _ _ _ _ f _ hfac
  have hdet_eval : ∀ t : Parameters E → ℝ,
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det =
        ∏ l : Fin m, MvPolynomial.eval t (f l) := by
    intro t
    have hsub : (covariance t).submatrix (Fin.cons i K) (Fin.cons j K) =
        (MvPolynomial.eval t).mapMatrix
          ((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K)) := by
      ext a b
      rfl
    rw [hsub, ← RingHom.map_det, hfac, map_prod]
  ext A
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hpos, ⟨t, rfl⟩, hdet0⟩
    rw [hdet_eval t, Finset.prod_eq_zero_iff] at hdet0
    rcases hdet0 with ⟨l, _, hl⟩
    exact ⟨⟨l, t, hl, rfl⟩, hpos⟩
  · rintro ⟨⟨l, t, hl, rfl⟩, hpos⟩
    refine ⟨hpos, ⟨t, rfl⟩, ?_⟩
    rw [hdet_eval t, Finset.prod_eq_zero_iff]
    exact ⟨l, Finset.mem_univ l, hl⟩
