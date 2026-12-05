import OMAStatements.S_mo_467019

open OMA.S_mo_467019 in
theorem hasDerivAt_u (x : ℝ) :
    HasDerivAt OMA.S_mo_467019.u (Real.exp (x ^ 2) * (2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact (Real.hasDerivAt_exp (x ^ 2)).comp x h1

theorem deriv_u : deriv OMA.S_mo_467019.u = fun x => Real.exp (x ^ 2) * (2 * x) := by
  funext x
  exact (hasDerivAt_u x).deriv

theorem deriv2_u (x : ℝ) :
    deriv (deriv OMA.S_mo_467019.u) x = (2 + 4 * x ^ 2) * Real.exp (x ^ 2) := by
  rw [deriv_u]
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h := (hasDerivAt_u x).mul h2
  rw [show (fun y : ℝ => Real.exp (y ^ 2) * (2 * y)) = (OMA.S_mo_467019.u * fun y => 2 * y) from rfl,
    h.deriv]
  simp only [OMA.S_mo_467019.u]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_467019.u
    fun_prop
  · fun_prop
  · intro x
    rw [deriv2_u]
    unfold OMA.S_mo_467019.u
    ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [deriv2_u] at h0 h1
    unfold OMA.S_mo_467019.u at h0 h1
    have e0 : Real.exp ((0 : ℝ) ^ 2) = 1 := by simp
    rw [e0] at h0
    have hc0 : c = -2 := by linarith
    subst hc0
    have hp : 0 < Real.exp ((1 : ℝ) ^ 2) := Real.exp_pos _
    nlinarith
