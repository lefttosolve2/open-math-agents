import OMAStatements.S_mo_260502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hsum
  have hterm : ∀ (x : ℝ) (n : ℤ),
      ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
    intro x n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have part1 : ∀ x : ℝ,
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hs : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) :=
      hsum.congr (fun n => (hterm x n).symm)
    exact le_of_le_of_eq (norm_tsum_le_tsum_norm hs) (tsum_congr (hterm x))
  refine ⟨part1, ?_⟩
  intro f hf
  filter_upwards [hf] with x hx
  rw [hx]
  exact part1 x
