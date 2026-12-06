import OMAStatements.S_mo_453827
import Mathlib

/-!
# Proof of MO 453827: Derivative of the standard mollifier on `(-1, 1)`

On the open neighborhood `{y | |y| < 1}` of `x`, `mollifier y = exp(-1 / (1 - y^2))`, so
`HasDerivAt.congr_of_eventuallyEq` reduces to the chain rule for `exp ∘ (-1 / (1 - y^2))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
  have hev : ∀ᶠ y in nhds x, OMA.S_mo_453827.mollifier y = Real.exp (-1 / (1 - y ^ 2)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [OMA.S_mo_453827.mollifier, hy]
  have hden : 1 - x ^ 2 ≠ 0 := by
    have hsq : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
    linarith
  have hden_deriv : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_sub 1
  have hinv : HasDerivAt (fun y : ℝ => (1 - y ^ 2)⁻¹)
      (-(-(2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2) x :=
    hden_deriv.inv hden
  have hfrac : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2))
      ((-1) * (-(-(2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2)) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul (-1 : ℝ)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)))
      (Real.exp (-1 / (1 - x ^ 2)) *
        ((-1) * (-(-(2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2))) x :=
    hfrac.exp
  have hmoll : OMA.S_mo_453827.mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by
    simp [OMA.S_mo_453827.mollifier, hx]
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hmoll]
  ring
