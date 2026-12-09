import OMAStatements.S_mse_248076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_248076.main := by
  intro f hf h0 hd x hx
  have hg : ∀ y, HasDerivAt (fun t => Real.exp (-t) * f t) (Real.exp (-y) * (deriv f y - f y)) y := by
    intro y
    have h1 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-y) * (-1)) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have h2 := h1.mul (hf y).hasDerivAt
    have e : Real.exp (-y) * (deriv f y - f y) = Real.exp (-y) * (-1) * f y + Real.exp (-y) * deriv f y := by
      ring
    rw [e]
    exact h2
  have hmono : StrictMono (fun t => Real.exp (-t) * f t) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [(hg y).deriv]
    exact mul_pos (Real.exp_pos _) (by linarith [hd y])
  have h3 := hmono hx
  have h4 : Real.exp (-0) * f 0 < Real.exp (-x) * f x := h3
  rw [h0, mul_zero] at h4
  by_contra hneg
  push_neg at hneg
  nlinarith [Real.exp_pos (-x)]
