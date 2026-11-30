import OMAStatements.S_mo_467019
import Mathlib

open OMA.S_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu : u = fun x => Real.exp (x ^ 2) := rfl
  have h1 : deriv u = fun x => 2 * x * Real.exp (x ^ 2) := by
    funext x
    have hB : HasDerivAt (fun x => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).exp
    rw [hu, hB.deriv]; ring
  have h2 : ∀ x, deriv (deriv u) x = (2 + 4 * x ^ 2) * Real.exp (x ^ 2) := by
    intro x
    rw [h1]
    have hA : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul (2:ℝ)
    have hB : HasDerivAt (fun x => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).exp
    exact (hA.mul hB).deriv.trans (by ring)
  refine ⟨by rw [hu]; fun_prop, by fun_prop, fun x => ?_, ?_⟩
  · rw [h2, hu]; ring
  · rintro ⟨c, hc⟩
    have a := hc 0
    have b := hc 1
    rw [h2, hu] at a b
    have he := Real.exp_pos 1
    norm_num at a b
    nlinarith
