import OMAStatements.S_mse_2825759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2825759.main := by
  intro a h1 hrec
  have key : ∀ n : ℕ, a (n + 1) = (2 : ℝ) ^ n / (4 * 2 ^ n - 3) := by
    intro n
    induction n with
    | zero => rw [h1]; norm_num
    | succ k ih =>
      rw [hrec (k + 1) (by omega), ih, pow_succ]
      have hx : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ k = x at hx ⊢
      have h3 : 4 * x - 3 ≠ 0 := by linarith
      have e : 2 * (x / (4 * x - 3)) / (4 * (x / (4 * x - 3)) + 1) = 2 * x / (8 * x - 3) := by
        rw [mul_div_assoc', mul_div_assoc', div_add_one h3, div_div_div_cancel_right₀ h3]
        congr 1
        ring
      rw [e]
      congr 1 <;> ring
  have hp : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (4 - 3 * ((2 : ℝ) ^ n)⁻¹)) Filter.atTop
      (nhds (1 / (4 - 3 * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (hp.const_mul 3)) (by norm_num)
  rw [show (1 : ℝ) / (4 - 3 * 0) = 1 / 4 by norm_num] at hlim
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine hlim.congr (fun n => ?_)
  rw [key n]
  have hx : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hx0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h3 : (4 : ℝ) * 2 ^ n - 3 ≠ 0 := by linarith
  have hi : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hden : (4 : ℝ) - 3 * ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by linarith
  rw [div_eq_div_iff hden h3]
  first
  | (field_simp; done)
  | (field_simp; ring)
