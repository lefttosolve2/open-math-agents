import OMAStatements.S_mo_369864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη hφ' hη' s t
  have hd : ∀ x, HasDerivAt (fun x => Real.cos (φ x) * Real.exp (-V (η x))) 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.cos (φ x)) (-Real.sin (φ x) * deriv φ x) x :=
      (hφ x).hasDerivAt.cos
    have h2 : HasDerivAt (fun x => V (η x)) (deriv V (η x) * deriv η x) x :=
      (hV (η x)).hasDerivAt.comp x (hη x).hasDerivAt
    have h3 : HasDerivAt (fun x => Real.exp (-V (η x)))
        (Real.exp (-V (η x)) * (-(deriv V (η x) * deriv η x))) x := h2.neg.exp
    have h4 := h1.mul h3
    have key : -Real.sin (φ x) * deriv φ x * Real.exp (-V (η x)) +
        Real.cos (φ x) * (Real.exp (-V (η x)) * -(deriv V (η x) * deriv η x)) = 0 := by
      rw [hφ' x, hη' x]
      ring
    rw [key] at h4
    exact h4
  have hdiff : Differentiable ℝ (fun x => Real.cos (φ x) * Real.exp (-V (η x))) :=
    fun x => (hd x).differentiableAt
  have := is_const_of_deriv_eq_zero hdiff (fun x => (hd x).deriv) s t
  exact this
