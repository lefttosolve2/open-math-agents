import OMAStatements.S_arxiv_2406_18855

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a
  dsimp only
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, Real.exp (-c (OMA.S_arxiv_2406_18855.grid i) (OMA.S_arxiv_2406_18855.grid (σ i)) -
        a (OMA.S_arxiv_2406_18855.grid i) - a (OMA.S_arxiv_2406_18855.grid (σ i)))) =
      Real.exp (-(∑ i : Fin n, c (OMA.S_arxiv_2406_18855.grid i) (OMA.S_arxiv_2406_18855.grid (σ i))) -
        2 * ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid i)) := by
    intro σ
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hperm : (∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid (σ i))) =
        ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid i) :=
      Equiv.sum_comp σ (fun i => a (OMA.S_arxiv_2406_18855.grid i))
    rw [hperm]
    ring
  constructor
  · congr 1
    exact Finset.sum_congr rfl fun σ _ => hprod σ
  · simp only [OMA.S_arxiv_2406_18855.partition]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add, sub_eq_add_neg]
    ring_nf
