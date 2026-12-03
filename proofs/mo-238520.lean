import OMAStatements.S_mo_238520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hd
  have hv : ∀ (u y : ℝ), deriv (fun v => OMA.S_mo_238520.L R k u v) y = 6 * y := by
    intro u y
    have hf : (fun v => OMA.S_mo_238520.L R k u v) =
        fun v => 3 * v ^ 2 + ((R/2)*u^2-(k/4)*u^4) := by
      funext v; simp only [OMA.S_mo_238520.L]; ring
    have h := ((hasDerivAt_pow 2 y).const_mul 3).add_const ((R/2)*u^2-(k/4)*u^4)
    rw [hf, h.deriv]; norm_num; ring
  have hu : ∀ (u y : ℝ), deriv (fun u => OMA.S_mo_238520.L R k u y) u = R * u - k * u ^ 3 := by
    intro u y
    have hf : (fun u => OMA.S_mo_238520.L R k u y) =
        fun u => 3*y^2 + ((R/2) * u ^ 2 - (k/4) * u ^ 4) := by
      funext v; simp only [OMA.S_mo_238520.L]; ring
    have h := (((hasDerivAt_pow 2 u).const_mul (R/2)).sub
        ((hasDerivAt_pow 4 u).const_mul (k/4))).const_add (3*y^2)
    rw [hf]
    rw [show (fun u => 3*y^2 + ((R/2) * u ^ 2 - (k/4) * u ^ 4)) =
      fun u => 3*y^2 + (((fun u : ℝ => (R/2) * u ^ 2) - fun u : ℝ => (k/4) * u ^ 4) : ℝ → ℝ) u from rfl, h.deriv]
    norm_num; ring
  simp only [hv, hu]
  rw [deriv_const_mul _ hd]
  ring
