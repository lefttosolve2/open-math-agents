import OMAStatements.S_mo_16303

namespace OMA.P_mo_16303
open OMA.S_mo_16303

theorem solution : ∀ (n : ℕ) (k a : Fin n → ℝ) (T : ℝ), T ≠ 0 →
  Real.exp (-(∑ i, ((k i)^2 + (k i+a i)^2))/(2*T)) =
  Real.exp (-(∑ i, (a i)^2)/(4*T)) *
    Real.exp (-(∑ i, (k i+a i/2)^2)/T) := by
  intro n k a T hT
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ i : Fin n, ((k i) ^ 2 + (k i + a i) ^ 2)) =
      (1 / 2 : ℝ) * (∑ i : Fin n, (a i) ^ 2) + 2 * (∑ i : Fin n, (k i + a i / 2) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum]
  field_simp [hT]
  ring

end OMA.P_mo_16303

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := OMA.P_mo_16303.solution
