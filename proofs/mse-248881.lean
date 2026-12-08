import OMAStatements.S_mse_248881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_248881.main := by
  set a : ℕ → ℝ := fun n => ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ) ^ 2) with ha
  have hpos : ∀ n, 0 ≤ a n := fun n => by
    simp only [ha]
    positivity
  have hrec : ∀ n, a (n + 1) = a n * ((2 * n + 1) / (2 * n + 2)) := by
    intro n
    simp only [ha]
    have hf : ((2 * (n + 1)).factorial : ℝ) = (2 * n + 2) * (2 * n + 1) * ((2 * n).factorial : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hg : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf, hg]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    first
    | (field_simp; ring)
    | (field_simp; done)
  have hb : ∀ n : ℕ, a n ^ 2 * (2 * n + 1) ≤ 1 := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ k ih =>
      rw [hrec]
      push_cast
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have e : (a k * ((2 * k + 1) / (2 * k + 2))) ^ 2 * (2 * ((k : ℝ) + 1) + 1)
          = a k ^ 2 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 3) / (2 * k + 2) ^ 2) := by
        first
        | (field_simp; ring)
        | (field_simp; done)
      rw [e]
      have hq : (2 * (k : ℝ) + 1) * (2 * k + 3) / (2 * k + 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hq0 : 0 ≤ (2 * (k : ℝ) + 1) * (2 * k + 3) / (2 * k + 2) ^ 2 := by positivity
      calc a k ^ 2 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 3) / (2 * k + 2) ^ 2)
          ≤ 1 * ((2 * (k : ℝ) + 1) * (2 * k + 3) / (2 * k + 2) ^ 2) := mul_le_mul_of_nonneg_right ih hq0
        _ ≤ 1 := by linarith
  have hsq : Filter.Tendsto (fun n => a n ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hb n, mul_nonneg (sq_nonneg (a n)) hn]
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs
  exact Filter.Tendsto.congr (fun n => Real.sqrt_sq (hpos n)) hs
