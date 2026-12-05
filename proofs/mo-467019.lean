import OMAStatements.S_mo_467019
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hd1 : ∀ x, HasDerivAt OMA.S_mo_467019.u (2 * x * Real.exp (x ^ 2)) x := by
    intro x
    have := (hasDerivAt_pow 2 x).exp
    have e : 2 * x * Real.exp (x ^ 2) = Real.exp (x ^ 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) := by
      norm_num <;> ring
    rw [e]
    exact this
  have hu' : deriv OMA.S_mo_467019.u = fun x => 2 * x * Real.exp (x ^ 2) := funext fun x => (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x => 2 * x * Real.exp (x ^ 2)) ((2 + 4 * x ^ 2) * Real.exp (x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_id' x).const_mul 2).mul (hd1 x)
    have e : (2 + 4 * x ^ 2) * Real.exp (x ^ 2) = 2 * 1 * Real.exp (x ^ 2) + 2 * x * (2 * x * Real.exp (x ^ 2)) := by
      ring
    rw [e]
    exact this
  have hu'' : deriv (deriv OMA.S_mo_467019.u) = fun x => (2 + 4 * x ^ 2) * Real.exp (x ^ 2) := by
    rw [hu']
    exact funext fun x => (hd2 x).deriv
  refine ⟨?_, by fun_prop, fun x => ?_, ?_⟩
  · unfold OMA.S_mo_467019.u
    exact Real.contDiff_exp.comp (contDiff_id.pow 2)
  · rw [hu'']
    simp only [OMA.S_mo_467019.u]
    ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [hu''] at h0 h1
    have e1 : Real.exp 1 > 0 := Real.exp_pos 1
    simp only [OMA.S_mo_467019.u] at h0 h1
    norm_num at h0 h1
    nlinarith
