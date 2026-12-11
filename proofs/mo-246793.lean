import OMAStatements.S_mo_246793
import Mathlib.Tactic

namespace OMA.P_mo_246793

open OMA.S_mo_246793

lemma main_disproof : ¬ (type_of% @OMA.S_mo_246793.main) := by
  intro hmain
  let a : ℝ → ℝ := fun t => 2 + Real.sin t
  have ha_smooth : ContDiff ℝ ⊤ a := contDiff_const.add Real.contDiff_sin
  have ha_per : Function.Periodic a (2 * Real.pi) := by
    intro t
    simp [a, Real.sin_add_two_pi]
  obtain ⟨c, b, hc, _, _, _, hquad, _⟩ := hmain a ha_smooth ha_per
  have hc0 : c 0 = -1 := by
    have h0 := hquad 0
    simp only [a, Real.sin_zero, add_zero, Complex.ofReal_ofNat] at h0
    have hsq : (c 0 + 1) ^ 2 = 0 := by linear_combination h0
    have hadd : c 0 + 1 = 0 := sq_eq_zero_iff.mp hsq
    linear_combination hadd
  have hdiff_c : DifferentiableAt ℝ c 0 :=
    (hc.differentiable (by simp)).differentiableAt
  have hda_real : HasDerivAt a 1 0 := by
    have h := (Real.hasDerivAt_sin 0).const_add (2 : ℝ)
    rw [Real.cos_zero] at h
    exact h
  have hda : HasDerivAt (fun t : ℝ => (a t : ℂ)) 1 0 := by
    simpa using hda_real.ofReal_comp
  have hdc : HasDerivAt c (deriv c 0) 0 := hdiff_c.hasDerivAt
  have hdlhs : HasDerivAt (fun t : ℝ => c t ^ 2 + (a t : ℂ) * c t)
      ((2 : ℕ) * c 0 ^ (2 - 1) * deriv c 0 + (1 * c 0 + (a 0 : ℂ) * deriv c 0)) 0 :=
    (hdc.pow 2).add (hda.mul hdc)
  have hdrhs : HasDerivAt (fun t : ℝ => c t ^ 2 + (a t : ℂ) * c t) 0 0 := by
    have heq : (fun t : ℝ => c t ^ 2 + (a t : ℂ) * c t) = fun _ => (-1 : ℂ) := funext hquad
    rw [heq]
    exact hasDerivAt_const (0 : ℝ) (-1 : ℂ)
  have hzero : (2 : ℕ) * c 0 ^ (2 - 1) * deriv c 0 + (1 * c 0 + (a 0 : ℂ) * deriv c 0) = 0 :=
    hdlhs.unique hdrhs
  simp only [hc0, a, Real.sin_zero, add_zero, Complex.ofReal_ofNat, Nat.cast_ofNat, pow_one] at hzero
  have hcontra : (-1 : ℂ) = 0 := by linear_combination hzero
  norm_num at hcontra

end OMA.P_mo_246793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246793.main) :=
  OMA.P_mo_246793.main_disproof
