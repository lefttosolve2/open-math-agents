import OMAStatements.S_mo_220082
import Mathlib

open scoped RealInnerProductSpace

private lemma energy_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℕ → H} (h : Orthonormal ℝ ψ) (a : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp h, mul_ite, mul_one, mul_zero, pow_two]
  simp [Finset.sum_ite_eq']

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E h hR hw he
  rw [energy_eq h, le_div_iff₀ hR, Finset.sum_mul]
  exact (Finset.sum_le_sum fun i hi => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)).trans he
