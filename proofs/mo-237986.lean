import OMAStatements.S_mo_237986
import Mathlib

namespace OMA.W256

open OMA.S_mo_237986 in
lemma dL : deriv L = fun x => Real.exp (2 * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).exp
  have h2 := h.div_const 2
  have : L = fun x : ℝ => Real.exp (2 * x) / 2 := rfl
  rw [this, h2.deriv]
  ring

lemma dE : deriv (fun x : ℝ => Real.exp (2 * x)) = fun x => 2 * Real.exp (2 * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).exp
  rw [h.deriv]
  ring

open OMA.S_mo_237986 in
lemma dR : deriv R = fun x => Real.exp (-2 * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * (-2)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2)).exp
  have h2 := (h.div_const 2).const_sub 1
  have : R = fun x : ℝ => 1 - Real.exp (-2 * x) / 2 := rfl
  rw [this, h2.deriv]
  ring

lemma dE' : deriv (fun x : ℝ => Real.exp (-2 * x)) = fun x => -2 * Real.exp (-2 * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * (-2)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2)).exp
  rw [h.deriv]
  ring

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  rw [OMA.W256.dL, OMA.W256.dR, OMA.W256.dE, OMA.W256.dE']
  simp only [OMA.S_mo_237986.L, OMA.S_mo_237986.R]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩ <;> norm_num
