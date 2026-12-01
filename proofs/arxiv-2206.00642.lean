import OMAStatements.S_arxiv_2206_00642
-- Credit: @Oceanswave

/-!
If each coefficient of a family of formal power series `J m` is interpolated by a polynomial
in `m` for `m ≥ 3`, then every coefficient of `J m ^ k` is likewise interpolated by a
polynomial in `m`, by induction on `k` using the Cauchy product formula.
-/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J hJ k
  induction k with
  | zero =>
    intro n
    refine ⟨Polynomial.C (if n = 0 then (1 : ℚ) else 0), fun _ _ => ?_⟩
    rw [pow_zero, coeff_one, Polynomial.eval_C]
  | succ _ ih =>
    intro n
    choose P hP using hJ
    choose Q hQ using ih
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q p.1 * P p.2, fun m hm => ?_⟩
    rw [pow_succ, coeff_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, hQ p.1 m hm, hP p.2 m hm]
