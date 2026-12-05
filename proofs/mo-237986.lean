import OMAStatements.S_mo_237986
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  have hL : ∀ x, HasDerivAt OMA.S_mo_237986.L (Real.exp (2*x)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul 2).exp.div_const 2)
    exact this.congr_deriv (by simp)
  have hL' : ∀ x, HasDerivAt (fun x => Real.exp (2*x)) (2 * Real.exp (2*x)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul 2).exp
    exact this.congr_deriv (by simp <;> ring)
  have hR : ∀ x, HasDerivAt OMA.S_mo_237986.R (Real.exp (-2*x)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul (-2)).exp.div_const 2).const_sub 1
    exact this.congr_deriv (by simp <;> ring)
  have hR' : ∀ x, HasDerivAt (fun x => Real.exp (-2*x)) (-2 * Real.exp (-2*x)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul (-2)).exp
    exact this.congr_deriv (by simp <;> ring)
  have dL : deriv OMA.S_mo_237986.L = fun x => Real.exp (2*x) := funext fun x => (hL x).deriv
  have dR : deriv OMA.S_mo_237986.R = fun x => Real.exp (-2*x) := funext fun x => (hR x).deriv
  have d1 : deriv (fun x => Real.exp (2*x)) = fun x => 2 * Real.exp (2*x) := funext fun x => (hL' x).deriv
  have d2 : deriv (fun x => Real.exp (-2*x)) = fun x => -2 * Real.exp (-2*x) := funext fun x => (hR' x).deriv
  intro x
  simp only [dL, dR, d1, d2, OMA.S_mo_237986.L, OMA.S_mo_237986.R]
  refine ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩
