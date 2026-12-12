import OMAStatements.S_mse_338535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_338535.main := by
  intro f h1 hs
  have claim : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * f (n + 1) = 2013 := by
    intro n
    induction n with
    | zero => norm_num [h1]
    | succ k ih =>
      have a := hs (k + 1 + 1) (by omega)
      have b := hs (k + 1) (by omega)
      rw [Finset.sum_range_succ, b] at a
      push_cast at a ⊢
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have e : ((k : ℝ) + 1) * (((k : ℝ) + 1 + 1) ^ 2 * f (k + 1 + 1) - 2013) = 0 := by
        linear_combination -a + ((k : ℝ) + 1) * ih
      have := (mul_eq_zero.mp e).resolve_left hk
      linear_combination this
  have c : ((2012 : ℝ) + 1) ^ 2 * f 2013 = 2013 := by exact_mod_cast claim 2012
  rw [eq_div_iff (by norm_num)]
  linarith
