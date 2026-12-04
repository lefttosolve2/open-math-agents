import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ ha hd
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h6a : (6 : ZMod p) * (a : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (6 * a) p).mp ha)
  have ha' : (a : ZMod p) ≠ 0 := right_ne_zero_of_mul h6a
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply h6a
    linear_combination 3 * (a : ZMod p) * h
  have hD : (a : ZMod p)^2 * (r : ZMod p)^2 -
      ((b : ZMod p)^2 - 4 * a * c) = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  let x : ZMod p := (-b - a*r) / (2*a)
  have hx : x * (2 * a) = -b - a*r := div_mul_cancel₀ _ (mul_ne_zero h2 ha')
  have h₁ : (a : ZMod p) * x^2 + b*x + c = 0 := by
    apply (mul_left_cancel₀ (show (4 : ZMod p)*a ≠ 0 by
      rw [show (4 : ZMod p) = 2*2 by ring]
      exact mul_ne_zero (mul_ne_zero h2 h2) ha'))
    rw [mul_zero]
    linear_combination (2*a*x + b - a*r) * hx + hD
  have h₂ : (a : ZMod p) * (x+r)^2 + b*(x+r) + c = 0 := by
    linear_combination h₁ + (r : ZMod p) * hx
  refine ⟨(x.val : ℤ), ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h₁
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h₂
