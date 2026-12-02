import OMAStatements.S_arxiv_2206_00642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J hJ k
  induction k with
  | zero =>
    intro n
    refine ⟨Polynomial.C (PowerSeries.coeff (R := ℚ) n 1), fun m _ => ?_⟩
    rw [pow_zero, Polynomial.eval_C]
  | succ k ih =>
    intro n
    choose Q hQ using ih
    choose P hP using hJ
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q p.1 * P p.2, fun m hm => ?_⟩
    rw [pow_succ, PowerSeries.coeff_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, hQ _ m hm, hP _ m hm]
