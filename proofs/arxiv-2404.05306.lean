import OMAStatements.S_arxiv_2404_05306

open Matrix Finset Set OMA.S_arxiv_2404_05306

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  classical
  intro n k m E _ _ i j K _ _ _ _ f _ hf
  have he (t : Parameters E → ℝ) :
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det = ∏ l, MvPolynomial.eval t (f l) := by
    change ((MvPolynomial.eval t).mapMatrix
      ((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K))).det = _
    rw [← RingHom.map_det, hf, map_prod]
  ext A
  simp only [mem_setOf_eq, mem_inter_iff,mem_iUnion,mem_image]
  constructor
  · rintro ⟨hd,⟨t,rfl⟩,hz⟩
    rw [he,prod_eq_zero_iff] at hz
    obtain ⟨l,_,hl⟩ := hz
    exact ⟨⟨l,t,hl,rfl⟩,hd⟩
  · rintro ⟨⟨l,t,ht,rfl⟩,hd⟩
    exact ⟨hd,⟨t,rfl⟩,by rw [he]; exact prod_eq_zero (mem_univ l) ht⟩
