import OMAStatements.S_mo_180380
import Mathlib

/-!
# First variation of scalar exponential ODE solution

Proves `OMA.S_mo_180380.main` by applying standard real derivative rules (`HasDerivAt.exp`,
`hasDerivAt_pow`, `HasDerivAt.const_mul`) and algebraic simplification (`ring`).
-/

open OMA.S_mo_180380

open OMA.S_mo_180380 in
theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε t
    have hf :
        HasDerivAt (fun s : ℝ => a * s + ε * (T * s ^ 2 / 2 - s ^ 3 / 3))
          (a * 1 + ε * (T * (2 * t ^ 1) / 2 - 3 * t ^ 2 / 3)) t :=
      ((hasDerivAt_id t).const_mul a).add
        ((((((hasDerivAt_pow 2 t).const_mul T).div_const 2).sub
          ((hasDerivAt_pow 3 t).div_const 3))).const_mul ε)
    exact (hf.exp).congr_deriv (by ring)
  · intro ε
    simp
  · exact ⟨by ring, by ring⟩
  · have hg :
        HasDerivAt (fun ε : ℝ => a * T + ε * (T * T ^ 2 / 2 - T ^ 3 / 3))
          (0 + 1 * (T * T ^ 2 / 2 - T ^ 3 / 3)) 0 :=
      (hasDerivAt_const (0 : ℝ) (a * T)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (T * T ^ 2 / 2 - T ^ 3 / 3))
    refine ((hg.exp).const_mul o).congr_deriv ?_
    simp only [zero_mul, add_zero, one_mul]
    ring
