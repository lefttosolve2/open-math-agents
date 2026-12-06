import OMAStatements.S_mo_467019

/-!
# Proof of OMA.S_mo_467019.main

Verifies smoothness of `u(x) = exp(x^2)` and `f(x) = -(2 + 4x^2)`, computes the
second derivative `u''(x) = (2 + 4x^2) u(x)`, and rules out any constant multiplier `c`.
-/

namespace OMA.P_mo_467019

open OMA.S_mo_467019

private lemma hasDerivAt_u (x : ℝ) :
    HasDerivAt u (2 * x * u x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt u (Real.exp (x ^ 2) * (2 * x)) x := h1.exp
  rw [show Real.exp (x ^ 2) * (2 * x) = 2 * x * u x by simp [u]; ring] at h2
  exact h2

private lemma deriv_u_eq : deriv u = fun x : ℝ => 2 * x * u x := by
  ext x
  exact (hasDerivAt_u x).deriv

private lemma deriv_deriv_u (x : ℝ) :
    deriv (deriv u) x = (2 + 4 * x ^ 2) * u x := by
  rw [deriv_u_eq]
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hprod := h1.mul (hasDerivAt_u x)
  have hsimp : 2 * u x + 2 * x * (2 * x * u x) = (2 + 4 * x ^ 2) * u x := by ring
  rw [hsimp] at hprod
  exact hprod.deriv

theorem main : ContDiff ℝ ⊤ u ∧
    ContDiff ℝ ⊤ (fun x : ℝ => -(2 + 4 * x ^ 2)) ∧
    (∀ x : ℝ, -(deriv (deriv u) x) = -(2 + 4 * x ^ 2) * u x) ∧
    ¬ ∃ c : ℝ, ∀ x : ℝ, -(deriv (deriv u) x) = c * u x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.pow 2).exp
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).neg
  · intro x
    rw [deriv_deriv_u x]
    ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [deriv_deriv_u 0] at h0
    rw [deriv_deriv_u 1] at h1
    have hu0 : u 0 = 1 := by simp [u]
    have hu1_pos : 0 < u 1 := Real.exp_pos _
    rw [hu0] at h0
    have hc_eq : c = -2 := by linarith
    rw [hc_eq] at h1
    linarith

end OMA.P_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main :=
  OMA.P_mo_467019.main
