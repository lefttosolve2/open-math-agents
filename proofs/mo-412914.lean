import OMAStatements.S_mo_412914

 theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hs : (∑ j : Fin n, (c - x j)) / n = c - (∑ j, x j) / n := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
  have he : (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) =
      -(∑ k, (x k - (∑ j, x j) / n)^2) := by
    rw [hs, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  constructor
  · rw [he, neg_div]
  · rw [he, neg_div]
    apply neg_nonpos.mpr
    exact div_nonneg (Finset.sum_nonneg (fun k hk => sq_nonneg _)) (Nat.cast_nonneg n)