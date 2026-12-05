import OMAStatements.S_mo_329929
import Mathlib

/-!
Take the pressure `p x y = x * (M + 1)`: it vanishes at the origin, has `x`-derivative
`M + 1` and `y`-derivative `0`, and the integral of the constant `|M + 1| = M + 1` over
`[0, 1]` is `M + 1 > M`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun z _ => z * (M + 1), zero_mul _, fun x y => ⟨hasDerivAt_mul_const (M + 1),
    hasDerivAt_const y (x * (M + 1)), zero_mul _⟩, ?_⟩
  rw [intervalIntegral.integral_const, abs_of_pos (by linarith : (0 : ℝ) < M + 1), smul_eq_mul]
  linarith
