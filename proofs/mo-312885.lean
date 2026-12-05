import OMAStatements.S_mo_312885
import Mathlib

/-!
The integral of `R * sinh (r / R)` from `0` to `a` is `R^2 * (cosh (a / R) - 1)` (antiderivative
`R^2 * cosh (r / R)`), and `f' = cosh (r / R)`; the identities follow by algebra.
For the second part take `a = R * log 2`, where `cosh (log 2) = 5 / 4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312885.main := by
  refine ⟨fun R a hR ha => ?_, fun R hR => ?_⟩
  · have hR0 : R ≠ 0 := hR.ne'
    have hG : ∀ r : ℝ, HasDerivAt (fun x => R ^ 2 * Real.cosh (x / R)) (R * Real.sinh (r / R)) r := by
      intro r
      have h := ((Real.hasDerivAt_cosh (r / R)).comp r ((hasDerivAt_id r).div_const R)).const_mul (R ^ 2)
      exact h.congr_deriv (by linear_combination (R * Real.sinh (r / R)) * mul_inv_cancel₀ hR0)
    have hint : ∫ r in (0:ℝ)..a, R * Real.sinh (r / R) = R ^ 2 * Real.cosh (a / R) - R ^ 2 * Real.cosh (0 / R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG r)
        ((by fun_prop : Continuous fun r : ℝ => R * Real.sinh (r / R)).intervalIntegrable 0 a)
    have hf : HasDerivAt (fun x => R * Real.sinh (x / R)) (Real.cosh (a / R)) a := by
      have h := ((Real.hasDerivAt_sinh (a / R)).comp a ((hasDerivAt_id a).div_const R)).const_mul R
      exact h.congr_deriv (by linear_combination (Real.cosh (a / R)) * mul_inv_cancel₀ hR0)
    have hs : 0 < Real.sinh (a / R) := Real.sinh_pos_iff.mpr (div_pos ha hR)
    have hfne : R * Real.sinh (a / R) ≠ 0 := (mul_pos hR hs).ne'
    intro f area rim
    have hd : deriv f a = Real.cosh (a / R) := hf.deriv
    have hfa : f a = R * Real.sinh (a / R) := rfl
    have hrim : rim = 2 * Real.pi * f a := rfl
    have harea : area = 2 * Real.pi * (R ^ 2 * Real.cosh (a / R) - R ^ 2) := by
      show 2 * Real.pi * (∫ r in (0:ℝ)..a, R * Real.sinh (r / R)) = _
      rw [hint, zero_div, Real.cosh_zero, mul_one]
    have e1 : (-1 / R ^ 2) * area = 2 * Real.pi * (1 - Real.cosh (a / R)) := by
      rw [harea]
      linear_combination (-(2 * Real.pi * (Real.cosh (a / R) - 1))) * mul_inv_cancel₀ (pow_ne_zero 2 hR0)
    have e2 : (deriv f a / f a) * rim = 2 * Real.pi * Real.cosh (a / R) := by
      rw [hd, hrim, hfa]
      linear_combination (2 * Real.pi * Real.cosh (a / R)) * mul_inv_cancel₀ hfne
    exact ⟨e1, e2, by rw [e1, e2]; ring⟩
  · refine ⟨R * Real.log 2, mul_pos hR (Real.log_pos one_lt_two), ?_⟩
    have h1 : R * Real.log 2 / R = Real.log 2 := mul_div_cancel_left₀ _ hR.ne'
    have h2 : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [h1, h2]
    constructor <;> ring
