import OMAStatements.S_arxiv_1907_09722

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  open OMA.S_arxiv_1907_09722 MvPolynomial Finset in
  intro m
  unfold starNearChromatic
  rw [sum_powerset]
  rw [sum_filter]
  simp only [card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro r hr
  have hcard (s : Finset (Fin m)) (hs : s ∈ powersetCard r univ) : s.card = r :=
    (mem_powersetCard.mp hs).2
  rw [sum_congr rfl (fun s hs => congrArg
    (fun k => C (((-1 : ℚ)^k+1)/2) * X (k+1) * X 1 ^ (m-k)) (hcard s hs))]
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [neg_one_pow_eq_ite]
  by_cases he : Even r
  · simp [he,mul_assoc]
  · simp [he]
