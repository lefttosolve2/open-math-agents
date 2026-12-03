import OMAStatements.S_mse_4507749
import Mathlib

open scoped ENNReal Nat

theorem OMA.exp2_4507749 (x : ℝ) :
    ∑' n : ℕ, x ^ (n + 2) / ((n + 2)! : ℝ) = Real.exp x - 1 - x := by
  have hs := Real.summable_pow_div_factorial x
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs1 : Summable (fun n : ℕ => x ^ (n + 1) / ((n + 1)! : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs
  rw [hexp, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]
  ring

theorem OMA.summ_4507749 (n : ℕ) :
    Summable (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ (n + 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := n + 2)).mpr (by omega)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun k => ?_)
  push_cast
  rw [one_div_pow]

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hL : ∀ n : ℕ, ENNReal.ofReal (OMA.S_mse_4507749.zeta (n + 2) / ((n + 2)! : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2)! : ℝ)) := by
    intro n
    unfold OMA.S_mse_4507749.zeta
    rw [← ENNReal.ofReal_tsum_of_nonneg]
    · congr 1
      rw [← tsum_div_const]
      exact tsum_congr (fun k => by rw [one_div_pow])
    · intro k; positivity
    · exact (OMA.summ_4507749 n).div_const _
  have hR : ∀ k : ℕ, ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1)) - 1 - 1 / ((k : ℝ) + 1)) =
      ∑' n : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2)! : ℝ)) := by
    intro k
    rw [← OMA.exp2_4507749, ENNReal.ofReal_tsum_of_nonneg]
    · intro n; positivity
    · exact (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial _)
  rw [tsum_congr hR, ENNReal.tsum_comm]
  refine tsum_congr (fun n => ?_)
  rw [← hL n]
