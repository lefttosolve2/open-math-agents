import OMAReductions.R_oeis_a247938_R1

-- Step oeis-a247938.R1.H1: hypothesis H1 of reduction oeis-a247938.R1
-- Credit: @pdosmeng-droid
-- H1 := ratio 5 = 135 / 128

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  have h5 : OMA.S_oeis_a247938.prime 5 = 11 := by
    change Nat.nth Nat.Prime 4 = 11
    exact Nat.nth_prime_four_eq_eleven

  have hs (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
    calc
      ArithmeticFunction.sigma 1 p = ArithmeticFunction.sigma 1 (p ^ 1) := by
        rw [pow_one]
      _ = ∑ x ∈ Finset.range (1 + 1), p ^ (1 * x) := by
        apply ArithmeticFunction.sigma_apply_prime_pow <;> assumption
      _ = 1 + p := by simp [Finset.sum_range_succ]

  have hm : ArithmeticFunction.IsMultiplicative (ArithmeticFunction.sigma 1) := by
    apply ArithmeticFunction.isMultiplicative_sigma
  have hmul : ArithmeticFunction.sigma 1 (23 * 89) =
      ArithmeticFunction.sigma 1 23 * ArithmeticFunction.sigma 1 89 := by
    apply hm.map_mul_of_coprime <;> decide

  unfold OMA.R_oeis_a247938_R1.H1 OMA.S_oeis_a247938.ratio
  rw [h5, show (2 : ℕ) ^ 11 - 1 = 23 * 89 by norm_num, hmul,
    hs 23 (by decide), hs 89 (by decide)]
  norm_num
