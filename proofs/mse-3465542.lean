import OMAStatements.S_mse_3465542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3465542.main := by
  intro a b c d ω ha hb hc hd h
  set r := max (b / a) (max (c / b) (d / c)) with hr
  have r1 : b / a ≤ r := le_max_left _ _
  have r2 : c / b ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have r3 : d / c ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have k1 : 0 ≤ r * a - b := by
    rw [div_le_iff₀ ha] at r1
    linarith
  have k2 : 0 ≤ r * b - c := by
    rw [div_le_iff₀ hb] at r2
    linarith
  have k3 : 0 ≤ r * c - d := by
    rw [div_le_iff₀ hc] at r3
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos hb ha) r1
  by_contra hcon
  push_neg at hcon
  have hx0 : 0 < ‖ω‖ := lt_trans hr0 hcon
  have e : (a : ℂ) * ω ^ 4 = ((r * a - b : ℝ) : ℂ) * ω ^ 3 + ((r * b - c : ℝ) : ℂ) * ω ^ 2 + ((r * c - d : ℝ) : ℂ) * ω + ((r * d : ℝ) : ℂ) := by
    push_cast
    linear_combination (ω - (r : ℂ)) * h
  have h1 : ‖(a : ℂ) * ω ^ 4‖ = a * ‖ω‖ ^ 4 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have key : a * ‖ω‖ ^ 4 ≤ (r * a - b) * ‖ω‖ ^ 3 + (r * b - c) * ‖ω‖ ^ 2 + (r * c - d) * ‖ω‖ + r * d := by
    rw [← h1, e]
    calc ‖((r * a - b : ℝ) : ℂ) * ω ^ 3 + ((r * b - c : ℝ) : ℂ) * ω ^ 2 + ((r * c - d : ℝ) : ℂ) * ω + ((r * d : ℝ) : ℂ)‖
        ≤ ‖((r * a - b : ℝ) : ℂ) * ω ^ 3‖ + ‖((r * b - c : ℝ) : ℂ) * ω ^ 2‖ + ‖((r * c - d : ℝ) : ℂ) * ω‖ + ‖((r * d : ℝ) : ℂ)‖ := by
          exact norm_add₄_le
      _ = (r * a - b) * ‖ω‖ ^ 3 + (r * b - c) * ‖ω‖ ^ 2 + (r * c - d) * ‖ω‖ + r * d := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg k1, Real.norm_of_nonneg k2,
            Real.norm_of_nonneg k3, Real.norm_of_nonneg (mul_pos hr0 hd).le]
  have q1 := mul_pos ha (pow_pos hx0 3)
  have q2 := mul_pos hb (pow_pos hx0 2)
  have q3 := mul_pos hc hx0
  have hpoly : 0 < (‖ω‖ - r) * (a * ‖ω‖ ^ 3 + b * ‖ω‖ ^ 2 + c * ‖ω‖ + d) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [key, hpoly]
