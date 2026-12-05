import OMAStatements.S_mse_1266094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1266094.main := by
  intro n x hx hprod
  have h1 : ∏ i, (4 * x i) ≤ ∏ i, (1 + x i) ^ 2 :=
    Finset.prod_le_prod (fun i _ => by have := hx i; positivity) (fun i _ => by nlinarith [sq_nonneg (x i - 1)])
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow] at h1
  have hP : 0 ≤ ∏ i, (1 + x i) := Finset.prod_nonneg (fun i _ => by have := hx i; positivity)
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [sq, ← mul_pow]
    norm_num
  by_contra hlt
  push_neg at hlt
  have hlt2 : (∏ i, (1 + x i)) ^ 2 < ((2 : ℝ) ^ n) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hP hlt) hP)]
  have hge : ((2 : ℝ) ^ n) ^ 2 ≤ 4 ^ n * ∏ i, x i := by
    rw [h4]
    nlinarith [mul_nonneg (sq_nonneg ((2 : ℝ) ^ n)) (sub_nonneg.2 hprod)]
  linarith
