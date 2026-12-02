import OMAStatements.S_mo_343530
import Mathlib
open OMA.S_mo_343530

theorem OMA.solution : type_of% @OMA.S_mo_343530.main := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro m
    refine ⟨by simpa [SamePrincipal] using h (m-1), ?_⟩
    rintro ⟨c, hc, R, hR⟩
    obtain ⟨C, hC⟩ := (h (m-1)).2 0
    let x := max (max R 0) (C/c)
    have hx : 0 ≤ x := le_trans (le_max_right R 0) (le_max_left ..)
    have hr : R ≤ x := le_trans (le_max_left R 0) (le_max_left ..)
    have hcx : C/c ≤ x := le_max_right ..
    have ha := hR x (by rwa [abs_of_nonneg hx])
    have hb := hC x
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, abs_of_nonneg hx] at hb
    rw [abs_of_nonneg hx] at ha
    have hp : 0 < 1+x := by linarith
    rw [Real.rpow_sub_one hp.ne'] at hb
    have hh := le_trans ha hb
    have hh' := (le_div_iff₀ hp).mp (show c * (1+x)^m ≤ (C * (1+x)^m)/(1+x) by simpa [mul_div_assoc] using hh)
    have hv : 0 < (1+x)^m := Real.rpow_pos_of_pos hp _
    have hh'' : (c*(1+x)) * (1+x)^m ≤ C * (1+x)^m := by linarith only [hh']
    have := le_of_mul_le_mul_right hh'' hv
    have := (div_le_iff₀ hc).mp hcx
    nlinarith
  · simpa [SamePrincipal] using h (-1)
  · refine ⟨1, zero_lt_one, 0, ?_⟩
    intro x _
    have hg : 0 < gaussian x := Real.exp_pos _
    simp only [Pi.add_apply, Pi.one_apply, Real.rpow_zero, mul_one]
    rw [abs_of_pos (by linarith : 0 < 1 + gaussian x)]
    linarith
