import OMAStatements.S_mo_103107

-- A right integral T vanishes off 1 (take f the indicator of g), so Tlin T y = y(1) T(1).
-- The coefficient of g x g⁻¹ at 1 is x(1), hence (ad h x)(1) = eps h · x(1).

open OMA.S_mo_103107 in
theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  classical
  intro k G _ _ _ T hT h x
  have hT0 : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have := hT (fun y => if y = g then 1 else 0) g
    simp at this
    exact this (Ne.symm hg)
  have hlin : ∀ y : MonoidAlgebra k G, Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold Tlin
    rw [Finset.sum_eq_single 1]
    · intro g _ hg
      rw [hT0 g hg, mul_zero]
    · simp
  rw [hlin, hlin]
  unfold ad eps
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply, smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp
  ring
