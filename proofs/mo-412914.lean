import OMAStatements.S_mo_412914

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ k, (c - x k) - (∑ j, (c - x j)) / n = -(x k - (∑ j, x j) / n) := by
    intro k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  simp_rw [key]
  have e : (∑ k, (x k - (∑ j, x j) / n) * -(x k - (∑ j, x j) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨e, ?_⟩
  rw [e, neg_nonpos]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · exact Nat.cast_nonneg n
