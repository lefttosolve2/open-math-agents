import OMAStatements.S_mo_369864

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη hφ' hη' s t
  set F : ℝ → ℝ := fun r => Real.cos (φ r) * Real.exp (-V (η r)) with hF
  have hd : ∀ r, HasDerivAt F 0 r := by
    intro r
    have h1 : HasDerivAt (fun r => Real.cos (φ r)) (-Real.sin (φ r) * deriv φ r) r := by
      have := (hφ r).hasDerivAt.cos
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun r => V (η r)) (deriv V (η r) * deriv η r) r :=
      (hV (η r)).hasDerivAt.comp r (hη r).hasDerivAt
    have h3 : HasDerivAt (fun r => Real.exp (-V (η r)))
        (Real.exp (-V (η r)) * -(deriv V (η r) * deriv η r)) r := by
      have := h2.neg.exp
      simpa [mul_comm] using this
    have h4 := h1.mul h3
    have h5 : -Real.sin (φ r) * deriv φ r * Real.exp (-V (η r)) +
        Real.cos (φ r) * (Real.exp (-V (η r)) * -(deriv V (η r) * deriv η r)) = 0 := by
      rw [hφ' r, hη' r]
      ring
    rw [h5] at h4
    exact h4
  have hc : ∀ x y, F x = F y := fun x y =>
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) x y
  exact hc s t
