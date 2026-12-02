import OMAStatements.S_mo_469808

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  have add : ∀ x y : ℝ, x * y < 1 → arctan x + arctan y = arctan ((x + y) / (1 - x * y)) :=
    fun x y h => arctan_add h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := four_mul_arctan_inv_5_sub_arctan_inv_239
    simpa [one_div] using this
  · rw [add _ _ (by norm_num)]; norm_num [arctan_one]
  · have h1 : 2 * arctan (1 / 2 : ℝ) = arctan (4 / 3) := by
      rw [two_mul, add _ _ (by norm_num)]; norm_num
    rw [h1, sub_eq_add_neg, ← arctan_neg, add _ _ (by norm_num)]; norm_num [arctan_one]
  · have h1 : 2 * arctan (1 / 3 : ℝ) = arctan (3 / 4) := by
      rw [two_mul, add _ _ (by norm_num)]; norm_num
    rw [h1, add _ _ (by norm_num)]; norm_num [arctan_one]
  · rw [add (1 / 2) (1 / 5) (by norm_num), add _ _ (by norm_num)]; norm_num [arctan_one]
