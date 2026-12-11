import OMAStatements.S_arxiv_1907_09722

open OMA.S_arxiv_1907_09722 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  classical
  rw [starNearChromatic, Finset.sum_powerset, Finset.sum_filter]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)) =
      ((Finset.univ : Finset (Fin m)).card.choose r) •
        (C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r)) from
    Finset.sum_powersetCard r (Finset.univ : Finset (Fin m)) (fun k =>
      C (((-1 : ℚ) ^ k + 1) / 2) * X (k + 1) * X 1 ^ (m - k))]
  by_cases hr : Even r
  · simp [hr, nsmul_eq_mul, mul_assoc]
  · simp [hr, neg_one_pow_eq_ite]
