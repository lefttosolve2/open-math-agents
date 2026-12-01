import OMAStatements.S_mo_236806

private theorem finiteProduct {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    (∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have denominator :
      (∏ j ∈ Finset.range (1 + N), (2 - z ^ j)) =
        2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j) := by
    calc
      _ = ∏ j ∈ Finset.range (1 + N), 2 * (1 - (1 / 2 : K) * z ^ j) := by
        apply Finset.prod_congr rfl
        intro j _
        field_simp
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have splitZero :
      (∏ j ∈ Finset.range (1 + N), (2 - z ^ j)) =
        ∏ j ∈ Finset.Icc 1 N, (2 - z ^ j) := by
    rw [Finset.prod_range_eq_mul_Ico (fun j => 2 - z ^ j) (n := 1 + N) (by omega),
      Nat.add_comm 1 N, Finset.Ico_add_one_right_eq_Icc]
    norm_num
  rw [← denominator, splitZero]
  simp only [one_div, Finset.prod_inv_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  refine ⟨finiteProduct N, fun k => ?_⟩
  exact congrArg (iteratedDeriv k) (funext (finiteProduct N))
