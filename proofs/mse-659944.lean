import OMAStatements.S_mse_659944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_659944.main := by
  intro φ hd h' h0
  have hf : ∀ x, HasDerivAt (fun x => Real.exp (-x) * φ x) 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
      have h := (hasDerivAt_neg x).exp
      rwa [mul_neg_one] at h
    have h2 : HasDerivAt φ (φ x) x := by
      have := (hd x).hasDerivAt
      rwa [h' x] at this
    have h3 := h1.mul h2
    have e : -Real.exp (-x) * φ x + Real.exp (-x) * φ x = 0 := by ring
    rw [e] at h3
    exact h3
  have hc : ∀ x, Real.exp (-x) * φ x = Real.exp (-0) * φ 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hf y).differentiableAt) (fun y => (hf y).deriv) x 0
  intro x
  simpa [h0] using hc x
