import OMAStatements.S_mo_255268
import Mathlib

/-! The reduction formula for `∫ cos ^ (n + 2)` with `n = 2` and the value of `∫ cos ^ 2` give
`∫_0^{2π} cos ^ 4 = 3π/4` (the boundary terms vanish because `sin 0 = sin (2π) = 0`). The bound on
`C ^ 4` follows by dividing by `3π/4 > 0`. -/

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h4 : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
    have h : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = _ := integral_cos_pow 2
    rw [h, integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
    push_cast
    ring
  refine ⟨h4, ?_⟩
  intro C hC
  rw [h4] at hC
  by_contra hn
  have h := not_le.1 hn
  nlinarith [mul_pos Real.pi_pos (sub_pos.2 h)]
