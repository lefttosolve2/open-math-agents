import OMAStatements.S_mo_150708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have h : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      norm_num [deriv_pow]
    rw [h]
    simpa using (by convert ((hasDerivAt_pow 3 z).const_mul (4 : ℂ)).deriv using 1 <;> ring_nf : deriv (fun w : ℂ => 4 * w ^ 3) z = 12 * z ^ 2)
  · intro x
    simp [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow]
