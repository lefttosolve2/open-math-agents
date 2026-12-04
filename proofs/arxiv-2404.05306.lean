import OMAStatements.S_arxiv_2404_05306

open OMA.S_arxiv_2404_05306
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  intro n k m E _ _ i j K _ _ _ _ f _ hFactorization
  have minor_zero (t : Parameters E → ℝ) :
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det = 0 ↔
        ∃ l, MvPolynomial.eval t (f l) = 0 := by
    have hMinor :
        ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det =
          MvPolynomial.eval t
            (((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K)).det) :=
      ((MvPolynomial.eval t).map_det _).symm
    rw [hMinor, hFactorization, map_prod]
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  apply Set.ext
  intro A
  change (A.PosDef ∧ (∃ t : Parameters E → ℝ, covariance t = A) ∧
      (A.submatrix (Fin.cons i K) (Fin.cons j K)).det = 0) ↔
    (A ∈ ⋃ l, covariance '' {t : Parameters E → ℝ | MvPolynomial.eval t (f l) = 0}) ∧
      A.PosDef
  constructor
  · rintro ⟨hPos, ⟨t, rfl⟩, hZero⟩
    obtain ⟨l, hl⟩ := (minor_zero t).mp hZero
    exact ⟨Set.mem_iUnion.mpr ⟨l, ⟨t, hl, rfl⟩⟩, hPos⟩
  · rintro ⟨hUnion, hPos⟩
    obtain ⟨l, hImage⟩ := Set.mem_iUnion.mp hUnion
    obtain ⟨t, ht, rfl⟩ := hImage
    exact ⟨hPos, ⟨t, rfl⟩, (minor_zero t).mpr ⟨l, ht⟩⟩
