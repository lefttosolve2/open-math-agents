import OMAStatements.S_mo_182967

/-! Put `x n = (n + c + 1) ^ b`: a summable family of nonnegative reals since `b < -1`. Hence
`s ↦ ∏ i ∈ s, a * x i` is summable over the finite sets of naturals; its sum is the value of the
product `∏ (1 + a * x n)`, and summing by cardinality gives the series in `a`. -/

theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c ha hb hc
  have hp (n : ℕ) : 0 < (n : ℝ) + (c + 1) := by positivity
  have hs := summable_finsetProd_of_summable_nonneg
    (fun i => mul_nonneg ha.le (Real.rpow_nonneg (hp i).le b))
    (Summable.mul_left a (by
      simpa [abs_of_pos (hp _), Real.rpow_neg (hp _).le] using
        (Real.summable_one_div_nat_add_rpow (c + 1) (-b)).2 (by linarith)))
  refine ⟨_, hasProd_one_add_of_hasSum_prod hs.hasSum,
    (hs.hasSum.tsum_fiberwise Finset.card).congr_fun fun k => ?_⟩
  unfold OMA.S_mo_182967.coefficient
  rw [← tsum_mul_left]
  exact tsum_congr fun s => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, show s.1.card = k from s.2]
