import OMAStatements.S_mse_69457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_69457.main := by
  have key : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p - q) ^ 2 ≤ |p ^ 2 - q ^ 2| := by
    intro p q hp hq
    rcases le_total q p with h | h
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  refine ⟨fun x => Real.sqrt |x|, ?_, ?_⟩
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε ^ 2, by positivity, fun {a b} hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    show abs (Real.sqrt (abs a) - Real.sqrt (abs b)) < ε
    have hp := Real.sq_sqrt (abs_nonneg a)
    have hq := Real.sq_sqrt (abs_nonneg b)
    have h1 := key (Real.sqrt |a|) (Real.sqrt |b|) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hp, hq] at h1
    have h2 := abs_abs_sub_abs_le_abs_sub a b
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  · intro K hK
    have hk : (0 : ℝ) ≤ K := K.2
    have hc : (0 : ℝ) < (K : ℝ) + 1 := by linarith
    have hu : 0 < 1 / ((K : ℝ) + 1) := by positivity
    have h := hK.dist_le_mul ((1 / ((K : ℝ) + 1)) ^ 2) 0
    have e1 : Real.sqrt |(1 / ((K : ℝ) + 1)) ^ 2| = 1 / ((K : ℝ) + 1) := by
      rw [abs_of_nonneg (pow_nonneg hu.le 2), Real.sqrt_sq hu.le]
    simp only [e1, abs_zero, Real.sqrt_zero, Real.dist_eq, sub_zero] at h
    rw [abs_of_pos hu, abs_of_pos (pow_pos hu 2)] at h
    have h3 : 1 ≤ (K : ℝ) * (1 / ((K : ℝ) + 1)) := by nlinarith
    have h4 : (K : ℝ) * (1 / ((K : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hc]
      linarith
    linarith
