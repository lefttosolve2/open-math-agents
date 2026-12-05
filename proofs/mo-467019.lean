import OMAStatements.S_mo_467019

namespace OMA.P_mo_467019

open OMA.S_mo_467019

theorem solution : type_of% @OMA.S_mo_467019.main := by
  have hu' : ∀ x : ℝ, HasDerivAt u (2 * x * u x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt u (Real.exp (x ^ 2) * (2 * x)) x := h1.exp
    rwa [show Real.exp (x ^ 2) * (2 * x) = 2 * x * u x by dsimp only [u]; ring] at h2
  have hdu : deriv u = fun x => 2 * x * u x := funext fun x => (hu' x).deriv
  have hu'' : ∀ x : ℝ, deriv (deriv u) x = (2 + 4 * x ^ 2) * u x := by
    intro x
    rw [hdu]
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 := h1.fun_mul (hu' x)
    rw [h2.deriv]
    ring
  refine ⟨by unfold u; fun_prop, by fun_prop, fun x => by rw [hu'' x]; ring, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [hu'' 0] at h0
  rw [hu'' 1] at h1
  have hu0 : u 0 = 1 := by simp [u]
  have hu1_pos : 0 < u 1 := Real.exp_pos _
  rw [hu0] at h0
  have hc_eq : c = -2 := by linarith
  rw [hc_eq] at h1
  nlinarith

end OMA.P_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main :=
  OMA.P_mo_467019.solution
