import OMAStatements.S_mo_415792
import Mathlib

theorem OMA.P415792.ident (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ (n - 2) / (Real.sqrt (2 * n * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) =
      1 / Real.sqrt (2 * Real.pi) * Real.exp n * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / ((n : ℝ) ^ 2 * Real.sqrt n) := by
    rw [Real.rpow_neg hx.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_two, ← Real.sqrt_eq_rpow, one_div]
  have h2 : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [show (2 : ℝ) * n * Real.pi = (2 * Real.pi) * n by ring, Real.sqrt_mul (by positivity)]
  have h3 : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n / Real.exp n := by
    rw [div_pow, Real.exp_one_pow]
  have h4 : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hs1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hx
  have he : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have hp : 0 < (n : ℝ) ^ (n - 2) := pow_pos hx _
  rw [h1, h2, h3, h4]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have hS := Stirling.factorial_isEquivalent_stirling
  have hd := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (n - 2))
    (l := Filter.atTop)).div hS
  refine hd.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact OMA.P415792.ident n hn
