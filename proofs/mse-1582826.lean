import OMAStatements.S_mse_1582826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1582826.main := by
  have hb : ∀ n : ℕ, 0 ≤ Real.sqrt ((n : ℝ) + 1) - Real.sqrt n ∧
      Real.sqrt ((n : ℝ) + 1) - Real.sqrt n ≤ Real.sqrt (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have hb2 := Real.sq_sqrt hn
    have hb0 := Real.sqrt_nonneg (n : ℝ)
    have hba : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hd0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) - Real.sqrt n := by linarith
    have he : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) * Real.sqrt ((n : ℝ) + 1)
        = 1 - (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) * Real.sqrt n := by
      linear_combination ha - hb2
    have h1 : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) * Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
      rw [he]
      linarith [mul_nonneg hd0 hb0]
    have h1' : 0 ≤ (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) * Real.sqrt ((n : ℝ) + 1) :=
      mul_nonneg hd0 (Real.sqrt_nonneg _)
    have hsq : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hr : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) ^ 2 * ((n : ℝ) + 1)
          = ((Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, ha]
      rw [hr]
      nlinarith
    refine ⟨hd0, ?_⟩
    calc Real.sqrt ((n : ℝ) + 1) - Real.sqrt n
        = Real.sqrt ((Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) ^ 2) := (Real.sqrt_sq hd0).symm
      _ ≤ Real.sqrt (1 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
  have hz : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.sqrt_zero] at h
    exact h
  exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2) hz
