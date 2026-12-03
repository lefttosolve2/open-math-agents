import OMAStatements.S_mo_467019
import Mathlib

open OMA.S_mo_467019 in
theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hd1 : deriv OMA.S_mo_467019.u = fun x => 2 * x * Real.exp (x ^ 2) := by
    funext x
    unfold OMA.S_mo_467019.u
    have := ((hasDerivAt_pow 2 x).exp).deriv
    rw [this]; push_cast; ring
  have hd2 : ∀ x, deriv (deriv OMA.S_mo_467019.u) x = (2 + 4 * x ^ 2) * OMA.S_mo_467019.u x := by
    intro x
    rw [hd1]
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h2 := (hasDerivAt_pow 2 x).exp
    have := (h1.mul h2).deriv
    simp only [Pi.mul_def] at this
    rw [this]; unfold OMA.S_mo_467019.u; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_467019.u
    exact Real.contDiff_exp.comp (contDiff_id.pow 2)
  · fun_prop
  · intro x; rw [hd2]; ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [hd2] at h0 h1
    unfold OMA.S_mo_467019.u at h0 h1
    have hp : 0 < Real.exp ((1:ℝ) ^ 2) := Real.exp_pos _
    simp at h0
    have h1' : -6 * Real.exp 1 = c * Real.exp 1 := by
      norm_num at h1 ⊢; linarith
    have : c = -6 := by
      have := mul_right_cancel₀ (Real.exp_pos 1).ne' h1'
      linarith
    linarith

