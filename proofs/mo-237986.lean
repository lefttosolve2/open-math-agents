import OMAStatements.S_mo_237986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  have hLdef : OMA.S_mo_237986.L = fun x : ℝ => Real.exp (2*x)/2 := rfl
  have hRdef : OMA.S_mo_237986.R = fun x : ℝ => 1 - Real.exp (-2*x)/2 := rfl
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (2*x)) (2 * Real.exp (2*x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul (2:ℝ)).exp
    exact h.congr_deriv (by ring)
  have hE' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-2*x)) (-2 * Real.exp (-2*x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul (-2:ℝ)).exp
    exact h.congr_deriv (by ring)
  have hL1 : deriv OMA.S_mo_237986.L = fun x : ℝ => Real.exp (2*x) := by
    funext x
    rw [hLdef]
    have h := (hE x).div_const 2
    exact (h.congr_deriv (by ring)).deriv
  have hL2 : deriv (deriv OMA.S_mo_237986.L) = fun x : ℝ => 2 * Real.exp (2*x) := by
    rw [hL1]
    funext x
    exact (hE x).deriv
  have hR1 : deriv OMA.S_mo_237986.R = fun x : ℝ => Real.exp (-2*x) := by
    funext x
    rw [hRdef]
    have h := ((hE' x).div_const 2).const_sub 1
    exact (h.congr_deriv (by ring)).deriv
  have hR2 : deriv (deriv OMA.S_mo_237986.R) = fun x : ℝ => -2 * Real.exp (-2*x) := by
    rw [hR1]
    funext x
    exact (hE' x).deriv
  intro x
  simp only [hL2, hR2]
  simp only [hL1, hR1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_237986.L]
    ring
  · simp only [OMA.S_mo_237986.R]
    ring
  · simp only [OMA.S_mo_237986.L, OMA.S_mo_237986.R]
    norm_num
  · norm_num
  · norm_num
  · norm_num
