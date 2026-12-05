import OMAStatements.S_mo_84019
import Mathlib

/-!
Write `s = sqrt (x ^ 2 - 1)`, so `s ^ 2 = x ^ 2 - 1` and `(x + s) * (x - s) = 1`. If
`y = log (x + s)` then `y ≥ 0` because `x + s ≥ 1`, and `cosh y = ((x + s) + (x + s)⁻¹) / 2 = x`.
Conversely, if `y ≥ 0` and `cosh y = x`, then `sinh y ≥ 0` and `sinh y ^ 2 = x ^ 2 - 1`, so
`s = sinh y` and `x + s = cosh y + sinh y = exp y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  constructor
  · intro hy
    have hs : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
    have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hs2)
    refine ⟨?_, ?_⟩
    · rw [hy]
      exact Real.log_nonneg (by linarith)
    · rw [hy, Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
      ring
  · rintro ⟨hy0, hc⟩
    have hsinh : Real.sqrt (x ^ 2 - 1) = Real.sinh y := by
      rw [← hc, show Real.cosh y ^ 2 - 1 = Real.sinh y ^ 2 by rw [Real.cosh_sq]; ring]
      exact Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hy0)
    rw [hsinh, ← hc, Real.cosh_add_sinh, Real.log_exp]
