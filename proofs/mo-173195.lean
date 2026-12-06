import OMAStatements.S_mo_173195

/-!
# mo-173195: the `q = 1` specialization is a geometric series

At `q = 1` the `n`-th coefficient is `∏_{i<n} (1 + 1) = 2ⁿ`, so the series is `∑ (2u)ⁿ = (1 - 2u)⁻¹`
for `‖2u‖ < 1` (`hasSum_geometric_of_norm_lt_one`).
-/

-- Problem: MathOverflow 173195
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have e : (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) * (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) =
      fun n : ℕ => (2 * u) ^ n := by
    funext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range, mul_pow]
    norm_num
  rw [e]
  exact hasSum_geometric_of_norm_lt_one hu
