import OMAStatements.S_mse_4507749
import Mathlib

/-!
# `∑ ζ(n)/n!` over `n ≥ 2` as a sum of exponential remainders

With `x_k = 1/(k+1)`: `ζ(m)/m! = ∑ k, x_k^m / m!` for `m ≥ 2`, all terms are nonnegative, so the
double sum may be interchanged (`ENNReal.tsum_comm`), and
`∑ n, x^(n+2)/(n+2)! = e^x - 1 - x` by the exponential series.
-/

open OMA.S_mse_4507749 in
theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hexp : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hsh : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp x - 1 - x) := by
    intro x
    have h := (hasSum_nat_add_iff' 2).mpr (hexp x)
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hsum : ∀ m : ℕ, 2 ≤ m → Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ m) := by
    intro m hm
    have h := (Real.summable_one_div_nat_pow (p := m)).mpr (by omega)
    have h2 := (summable_nat_add_iff 1).mpr h
    simpa using h2
  have step1 : ∀ n : ℕ, ENNReal.ofReal (zeta (n + 2) / ((n + 2).factorial : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
    intro n
    unfold zeta
    rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
    · congr 1
      funext k
      rw [one_div_pow]
    · intro k
      positivity
    · exact (hsum (n + 2) (by omega)).div_const _
  have step3 : ∀ k : ℕ,
      ∑' n : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2).factorial : ℝ)) =
        ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1)) - 1 - 1 / ((k : ℝ) + 1)) := by
    intro k
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsh _).summable,
      (hsh _).tsum_eq]
  calc ∑' n : ℕ, ENNReal.ofReal (zeta (n + 2) / ((n + 2).factorial : ℝ))
      = ∑' n : ℕ, ∑' k : ℕ,
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
        tsum_congr step1
    _ = ∑' k : ℕ, ∑' n : ℕ,
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
        ENNReal.tsum_comm
    _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1)) - 1 - 1 / ((k : ℝ) + 1)) :=
        tsum_congr step3
