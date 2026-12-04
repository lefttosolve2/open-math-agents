import OMAStatements.S_mse_4507749
import Mathlib

open scoped ENNReal

/-- The tail of the exponential series from index two. -/
lemma OMA.aux_exp_tail (x : ℝ) :
    ∑' n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) = Real.exp x - 1 - x := by
  have hs : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial x
  have h1 := hs.sum_add_tsum_nat_add 2
  have h2 : ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  rw [h2] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, zero_add] at h1
  linarith

lemma OMA.aux_summable_tail (x : ℝ) :
    Summable (fun n : ℕ => x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) :=
  (summable_nat_add_iff (f := fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) 2).mpr
    (Real.summable_pow_div_factorial x)

lemma OMA.aux_summable_p (n : ℕ) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n + 2)) := by
  have h : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (n + 2)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h' := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ (n + 2)) 1).mpr h
  refine h'.congr ?_
  intro k
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have key : ∀ n : ℕ,
      ENNReal.ofReal (OMA.S_mse_4507749.zeta (n + 2) / (Nat.factorial (n + 2) : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) := by
    intro n
    unfold OMA.S_mse_4507749.zeta
    rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
    · congr 1
      ext k
      rw [one_div_pow]
    · intro k
      positivity
    · exact (OMA.aux_summable_p n).div_const _
  simp_rw [key]
  rw [ENNReal.tsum_comm]
  congr 1
  ext k
  rw [← ENNReal.ofReal_tsum_of_nonneg, OMA.aux_exp_tail]
  · intro n
    positivity
  · exact OMA.aux_summable_tail _
