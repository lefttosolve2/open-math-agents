import OMAStatements.S_mo_260502

namespace OMA.P_mo_260502

open OMA.S_mo_260502 MeasureTheory

theorem solution : ∀ c : ℤ → ℂ, Summable (fun n => ‖c n‖) →
    (∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑' n : ℤ, ‖c n‖) ∧
    (∀ f : ℝ → ℂ, (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), f x = ∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)) →
      ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ‖f x‖ ≤ ∑' n : ℤ, ‖c n‖) := by
  intro c hc
  have hbound : ∀ x : ℝ,
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤
      ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hnorm : ∀ n : ℤ,
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
      intro n
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hnorm] using hc
    calc
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
          ≤ ∑' n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ :=
            norm_tsum_le_tsum_norm hsum
      _ = ∑' n : ℤ, ‖c n‖ := by simp_rw [hnorm]
  refine ⟨hbound, fun f hf => ?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact hbound x

end OMA.P_mo_260502

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := OMA.P_mo_260502.solution
