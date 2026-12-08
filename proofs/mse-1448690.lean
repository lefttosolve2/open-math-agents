import OMAStatements.S_mse_1448690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1448690.main := by
  have hb3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : Filter.Tendsto (fun n : ℕ => Real.sqrt 3 ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb3
  have hform : ∀ n : ℕ, Real.sqrt ((3 : ℝ) ^ n + (3 : ℝ) ^ (-(n : ℝ))) - Real.sqrt ((3 : ℝ) ^ n + (3 : ℝ) ^ ((n : ℝ) / 2))
      = Real.sqrt ((Real.sqrt 3 ^ n) ^ 2 + ((Real.sqrt 3 ^ n)⁻¹) ^ 2) - Real.sqrt ((Real.sqrt 3 ^ n) ^ 2 + Real.sqrt 3 ^ n) := by
    intro n
    have h1 : (3 : ℝ) ^ n = (Real.sqrt 3 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hs3]
    have h2 : (3 : ℝ) ^ (-(n : ℝ)) = ((Real.sqrt 3 ^ n)⁻¹) ^ 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, h1, inv_pow]
    have h3 : (3 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt 3 ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h2, h3, h1]
  have key : ∀ b : ℝ, 2 ≤ b →
      -1 / 2 ≤ Real.sqrt (b ^ 2 + (b⁻¹) ^ 2) - Real.sqrt (b ^ 2 + b) ∧
      Real.sqrt (b ^ 2 + (b⁻¹) ^ 2) - Real.sqrt (b ^ 2 + b) ≤ -1 / 2 + 2 * b⁻¹ := by
    intro b hb2
    have ht : b * b⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have ht0 : 0 < b⁻¹ := inv_pos.mpr (by linarith)
    have ht1 : b⁻¹ ≤ 1 / 2 := by nlinarith
    have htt : b⁻¹ * b⁻¹ ≤ b⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left ht1 ht0.le
    have hA : Real.sqrt (b ^ 2 + (b⁻¹) ^ 2) ≤ b + b⁻¹ := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hA' : b ≤ Real.sqrt (b ^ 2 + (b⁻¹) ^ 2) := (Real.le_sqrt (by linarith) (by positivity)).mpr (by nlinarith)
    have hB : Real.sqrt (b ^ 2 + b) ≤ b + 1 / 2 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hB' : b + 1 / 2 - b⁻¹ ≤ Real.sqrt (b ^ 2 + b) := (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
    constructor <;> linarith
  have hup : Filter.Tendsto (fun n : ℕ => -1 / 2 + 2 * (Real.sqrt 3 ^ n)⁻¹) Filter.atTop (nhds (-1 / 2)) := by
    have h := ((tendsto_inv_atTop_zero.comp hb).const_mul 2).const_add (-1 / 2 : ℝ)
    rw [mul_zero, add_zero] at h
    exact h
  have hmain : Filter.Tendsto (fun n : ℕ => Real.sqrt ((Real.sqrt 3 ^ n) ^ 2 + ((Real.sqrt 3 ^ n)⁻¹) ^ 2) - Real.sqrt ((Real.sqrt 3 ^ n) ^ 2 + Real.sqrt 3 ^ n)) Filter.atTop (nhds (-1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hb.eventually_ge_atTop 2] with n hn
      exact (key _ hn).1
    · filter_upwards [hb.eventually_ge_atTop 2] with n hn
      exact (key _ hn).2
  exact Filter.Tendsto.congr (fun n => (hform n).symm) hmain
