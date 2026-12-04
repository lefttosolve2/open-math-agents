import OMAStatements.S_arxiv_2509_06610

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev hsum hne hp hμ hτ
  have hpoint (i : Fin 3) :
      (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
    field_simp [(hev i).ne']
    ring
  have hshift : (∑ i, (ev i - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    norm_num
  have hsums : (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, (1 / ev i - 1) := by
    simp only [hpoint, Finset.sum_add_distrib, hshift, add_zero]
  have hpos : 0 < ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hev i).le)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, Finset.mem_univ i, mul_pos (sq_pos_of_ne_zero ?_) (hev i)⟩
    apply sub_ne_zero.mpr
    intro heq
    apply hi
    simpa using ((div_eq_iff (hev i).ne').mp heq).symm
  rw [hsums] at hpos
  have hden : (2 : ℝ) * μ ≠ 0 := mul_ne_zero (by norm_num) hμ.ne'
  rw [hsums, mul_left_inj' hpos.ne', neg_inj, div_eq_div_iff hden hτ.ne', one_mul,
    eq_div_iff hp.ne', mul_comm p τ]
