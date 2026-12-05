import OMAStatements.S_mo_467019

open OMA.S_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu (x : ℝ) : HasDerivAt u (2 * x * u x) x := by
    unfold u
    convert ((hasDerivAt_id x).pow 2).exp using 1 <;> simp <;> ring
  have hdu : deriv u = fun x => 2 * x * u x := funext fun x => (hu x).deriv
  have lap (x : ℝ) : -(deriv (deriv u) x) = -(2 + 4*x^2)*u x := by
    have h : deriv (fun y : ℝ => 2*y*u y) x = _ :=
      (((hasDerivAt_id x).const_mul 2).mul (hu x)).deriv
    rw [hdu, h]
    dsimp
    ring
  refine ⟨by unfold u; fun_prop, by fun_prop, lap, ?_⟩
  rintro ⟨c,hc⟩
  have h (x : ℝ) := (lap x).symm.trans (hc x)
  have h0 := h 0
  have h1 := h 1
  have hn : u 1 ≠ 0 := Real.exp_ne_zero _
  have he := mul_right_cancel₀ hn h1
  norm_num [u] at h0
  norm_num at he
  linarith
