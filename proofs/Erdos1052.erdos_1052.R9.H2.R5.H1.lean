import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R5

open EuclideanGeometry 
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R5.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R9_H2_R5.H1
  intro S f hf hprod
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 1 + x ≤ Real.exp (x - x ^ 2 / 3) := by
    intro x h0 h1
    have hy : 0 ≤ x - x ^ 2 / 3 := by nlinarith
    have hq : 1 + (x - x ^ 2 / 3) + (x - x ^ 2 / 3) ^ 2 / 2 ≤ Real.exp (x - x ^ 2 / 3) := by
      first
        | exact Real.quadratic_le_exp_of_nonneg hy
        | (have := Real.sum_le_exp_of_nonneg hy 3
           norm_num [Finset.sum_range_succ, Nat.factorial] at this
           linarith)
    have hp : x ≤ (x - x ^ 2 / 3) + (x - x ^ 2 / 3) ^ 2 / 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ 1 / 6 - x / 3 by linarith), sq_nonneg (x ^ 2)]
    linarith
  have hprod2 : ∏ p ∈ S, (1 + f p) ≤ ∏ p ∈ S, Real.exp (f p - f p ^ 2 / 3) :=
    Finset.prod_le_prod (fun p hp => by linarith [(hf p hp).1])
      (fun p hp => key _ (hf p hp).1 (hf p hp).2)
  rw [← Real.exp_sum] at hprod2
  by_contra hcon
  push_neg at hcon
  have h1 : Real.exp (∑ p ∈ S, (f p - f p ^ 2 / 3)) ≤ Real.exp (2 / 9) := Real.exp_le_exp.mpr hcon
  have h2 : Real.exp (2 / 9) < 5 / 4 := by
    have hb := Real.exp_bound (x := 2 / 9) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 4)
      (by norm_num)
    have hb2 := (abs_le.mp hb).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9)] at hb2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
    linarith
  linarith
