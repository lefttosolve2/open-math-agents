import OMAStatements.S_mo_307560
import Mathlib

open OMA.S_mo_307560

namespace OMA.S_mo_307560.Aux

noncomputable def G (p u : ℝ) : ℝ :=
  (2/3) * (Real.log u + 1) / u + u ^ 2 / 9 - 7 / (9 * u)
    - p * (Real.log u / (3 * u ^ 2) - 2 / (9 * u ^ 2) + 2 * u / 9)

lemma hasDeriv (p u : ℝ) (hu : 0 < u) :
    HasDerivAt (G p) ((u - p) * (7 / (9 * u ^ 3) + 2 / 9 - 2 * Real.log u / (3 * u ^ 3))) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hL : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
  have hI : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h1 := ((hL.add_const 1).const_mul (2/3)).div hI hu0
  have h2 := (hI.pow 2).div_const 9
  have h3 := (hI.const_mul 9).inv (by positivity : (9 * u) ≠ 0)
  have h4 := (hL.div ((hI.pow 2).const_mul 3) (by show (3 * u ^ 2) ≠ 0; positivity)).sub
    (((hI.pow 2).const_mul 9).inv (by show (9 * u ^ 2) ≠ 0; positivity)|>.const_mul 2)
  have h5 := (hI.const_mul 2).div_const 9
  have hall := ((h1.add h2).sub (h3.const_mul 7)).sub ((h4.add h5).const_mul p)
  refine HasDerivAt.congr_deriv (f := G p) hall ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  field_simp
  ring

end OMA.S_mo_307560.Aux

theorem OMA.solution : type_of% @OMA.S_mo_307560.main := by
  intro p hp
  have hsub : Set.uIcc p 1 ⊆ Set.Ioi 0 := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hp h1
    · exact lt_of_lt_of_le one_pos h1
  have hcont : ContinuousOn (fun u : ℝ => (u - p) *
      (7 / (9 * u ^ 3) + 2 / 9 - 2 * Real.log u / (3 * u ^ 3))) (Set.uIcc p 1) := by
    intro x hx
    have hx0 : 0 < x := hsub hx
    apply ContinuousAt.continuousWithinAt
    have : x ≠ 0 := hx0.ne'
    fun_prop (disch := positivity)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Aux.G p) (f' := fun u => (u - p) *
      (7 / (9 * u ^ 3) + 2 / 9 - 2 * Real.log u / (3 * u ^ 3))) (a := p) (b := 1)
    (fun x hx => Aux.hasDeriv p x (hsub hx)) (hcont.intervalIntegrable)
  rw [hint]
  simp only [Aux.G, Real.log_one]
  have hp0 : p ≠ 0 := hp.ne'
  field_simp
  ring
