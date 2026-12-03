import OMAStatements.S_mo_235894

namespace OMA.P_mo_235894
open OMA.S_mo_235894 Polynomial Polynomial.Chebyshev

theorem solution : ∀ (n : ℕ) (a : ℕ → ℝ) (θ : ℝ),
    (∑ k ∈ Finset.range n, C (a k) * T ℝ (k : ℤ)).eval (Real.cos θ) =
      ∑ k ∈ Finset.range n, a k * Real.cos ((k : ℝ) * θ) := by
  intro n a θ
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
  norm_cast

end OMA.P_mo_235894

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := OMA.P_mo_235894.solution
