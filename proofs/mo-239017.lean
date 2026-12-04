import OMAStatements.S_mo_239017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have h1 : HasDerivAt (fun w : ℂ => w - 2*w^2) (1 - 4*z) z := by
    have h := (hasDerivAt_id' z).sub ((hasDerivAt_pow 2 z).const_mul (2:ℂ))
    exact h.congr_deriv (by first | (norm_num; done) | (norm_num; ring))
  have h2 : HasDerivAt (fun w : ℂ => -Complex.I*(w+2*w^2)) (-Complex.I*(1+4*z)) z := by
    have h := ((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul (2:ℂ))).const_mul
      (-Complex.I)
    exact h.congr_deriv (by first | (norm_num; done) | (norm_num; ring))
  have h3 : HasDerivAt (fun w : ℂ => -2*Complex.I*w^3) (-6*Complex.I*z^2) z := by
    have h := (hasDerivAt_pow 3 z).const_mul (-2*Complex.I)
    exact h.congr_deriv (by first | (norm_num; done) | (norm_num; ring))
  rw [h1.deriv, h2.deriv, h3.deriv]
  refine ⟨?_, by norm_num⟩
  linear_combination ((1+4*z)^2 + 36*z^4) * Complex.I_sq
