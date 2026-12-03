import OMAStatements.S_arxiv_2406_18855

open OMA.S_arxiv_2406_18855 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a
  dsimp only
  constructor
  · congr 1
    apply sum_congr rfl
    intro σ _
    rw [← Real.exp_sum]
    congr 1
    have h : ∑ i : Fin n, a (grid (σ i)) = ∑ i : Fin n, a (grid i) := Equiv.sum_comp σ (fun i : Fin n => a (grid i))
    simp [sum_sub_distrib, sum_neg_distrib, h]
    ring
  · unfold partition
    have he (σ : Equiv.Perm (Fin n)) :
        Real.exp (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i)) =
        Real.exp (-(∑ i : Fin n, c (grid i) (grid (σ i)))) *
          Real.exp (-2 * ∑ i : Fin n, a (grid i)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [← sum_mul]
    ring
