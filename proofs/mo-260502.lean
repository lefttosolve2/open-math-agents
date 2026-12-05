import OMAStatements.S_mo_260502
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hconv : Summable (fun n : ℤ => c n * Complex.exp (((2 * Real.pi * (n : ℝ) * (0 : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    apply Summable.of_norm
    simpa using hc
  have hbound : ∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hs : Summable (fun n : ℤ => c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      apply Summable.of_norm
      simpa [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im] using hc
    calc
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∑' n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ := norm_tsum_le_tsum_norm hs.norm
      _ = ∑' n : ℤ, ‖c n‖ := by
        apply tsum_congr
        intro n
        rw [norm_mul, Complex.norm_exp]
        simp
  refine ⟨hbound, ?_⟩
  intro f hf
  filter_upwards [hf] with x hx
  rw [hx]
  exact hbound x
