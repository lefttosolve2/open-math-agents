import OMAStatements.S_mo_369864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη h1 h2 s t
  let g : ℝ → ℝ := fun s => Real.cos (φ s) * Real.exp (-V (η s))
  have hd : ∀ x, HasDerivAt g 0 x := by
    intro x
    have a := (Real.hasDerivAt_cos (φ x)).comp x (hφ x).hasDerivAt
    have b := ((hV (η x)).hasDerivAt.comp x (hη x).hasDerivAt).neg.exp
    have c := a.mul b
    have e : -Real.sin (φ x) * deriv φ x * Real.exp ((-V ∘ η) x) +
        Real.cos (φ x) * (Real.exp ((-V ∘ η) x) * -(deriv V (η x) * deriv η x)) = 0 := by
      rw [h1 x, h2 x]; ring
    exact (c.congr_deriv e : _)
  have := is_const_of_deriv_eq_zero (f := g)
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t
  exact this
