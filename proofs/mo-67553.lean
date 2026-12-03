import OMAStatements.S_mo_67553

/- Credit: @MattGaiser. Independent finite-sum expansion and ring identities.
Statement: @Genbox #87507. Source: Michael Hardy, MathOverflow67553.
No general derivative/product-rule framework is claimed. -/

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    have he (i : Fin n) :
        (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n) =
          f i * g i - (f i * (∑ j, g j)) / n -
            ((∑ j, f j) * g i) / n + ((∑ j, f j) * (∑ j, g j)) / (n:ℝ)^2 := by
      field_simp
      <;> ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
