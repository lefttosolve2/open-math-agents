import OMAStatements.S_mse_1297035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1297035.main := by
  intro a b ha hb
  have key : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) - Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b) + (a + b) / 2 ∧
      (n : ℝ) - Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b) + (a + b) / 2 ≤ ((a - b) ^ 2 / 4) / n := by
    intro n hn
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) ≤ (n : ℝ) + a := by linarith
    have h2 : (0 : ℝ) ≤ (n : ℝ) + b := by linarith
    have hS0 : 0 ≤ Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hS2 : (Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b)) ^ 2 = ((n : ℝ) + a) * ((n : ℝ) + b) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    generalize Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b) = S at hS0 hS2 ⊢
    have hE : ((n : ℝ) + (a + b) / 2 - S) * ((n : ℝ) + (a + b) / 2 + S) = (a - b) ^ 2 / 4 := by
      linear_combination (-1 : ℝ) * hS2
    have hc : (0 : ℝ) < (n : ℝ) + (a + b) / 2 := by linarith
    have hup : S ≤ (n : ℝ) + (a + b) / 2 := by nlinarith [sq_nonneg (a - b), hS0, hS2, hc]
    have hxpos : (0 : ℝ) < n := by linarith
    constructor
    · linarith
    · rw [le_div_iff₀ hxpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hup) (add_nonneg (by linarith : (0 : ℝ) ≤ (a + b) / 2) hS0)]
  have hd : Filter.Tendsto (fun n : ℕ => ((a - b) ^ 2 / 4) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hE : Filter.Tendsto (fun n : ℕ => (n : ℝ) - Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b) + (a + b) / 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hd
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (key n hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (key n hn).2
  have h2 := hE.sub_const ((a + b) / 2)
  rw [zero_sub] at h2
  exact h2.congr (fun n => by ring)
