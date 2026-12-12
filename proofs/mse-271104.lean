import OMAStatements.S_mse_271104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_271104.main := by
  have key : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ ∏ k ∈ Finset.Icc 1 (n + 1), (2 * (k : ℝ)) / (2 * k + 1) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (show 1 ≤ m + 1 + 1 by omega)]
      generalize ∏ i ∈ Finset.Icc 1 (m + 1), (2 * (i : ℝ)) / (2 * i + 1) = p at ih ⊢
      push_cast
      have hr : 0 ≤ 2 * ((m : ℝ) + 1 + 1) / (2 * ((m : ℝ) + 1 + 1) + 1) := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hr)
      have e : 1 / ((m : ℝ) + 2) * (2 * ((m : ℝ) + 1 + 1) / (2 * ((m : ℝ) + 1 + 1) + 1)) = 2 / (2 * (m : ℝ) + 5) := by
        have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
        have h2 : 2 * ((m : ℝ) + 1 + 1) + 1 ≠ 0 := by positivity
        have h3 : 2 * (m : ℝ) + 5 ≠ 0 := by positivity
        first
        | (field_simp; ring)
        | field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  intro hs
  have hs2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) key hs
  have e : (fun n : ℕ => 1 / ((n : ℝ) + 2)) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    funext n
    push_cast
    ring
  rw [e] at hs2
  have hs3 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).mp hs2
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop _ hs3.hasSum.tendsto_sum_nat
