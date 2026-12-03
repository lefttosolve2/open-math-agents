import OMAStatements.S_mo_301754
import Mathlib

-- Credit: @Oceanswave

/-!
Closed-form pointwise solution of `w + a * max 0 (g + w) = f` for `a ≥ 0`: the sign of `g + w`
matches the sign of `f + g`, yielding `w = (f - a * g) / (1 + a)` when `0 ≤ f + g` and `w = f`
otherwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : 0 < 1 + a := by linarith
  by_cases hfg : 0 ≤ f + g
  · rw [if_pos hfg]
    constructor
    · intro hw
      have hgw : 0 ≤ g + w := by
        by_contra hlt
        have hlt' : g + w < 0 := lt_of_not_ge hlt
        rw [max_eq_left hlt'.le, mul_zero, add_zero] at hw
        linarith
      rw [max_eq_right hgw] at hw
      have hmul : w * (1 + a) = f - a * g := by
        calc
          w * (1 + a) = (w + a * (g + w)) - a * g := by ring
          _ = f - a * g := by rw [hw]
      exact (eq_div_iff h1a.ne').mpr hmul
    · intro hw
      have hmul : (f - a * g) / (1 + a) * (1 + a) = f - a * g :=
        div_mul_cancel₀ (f - a * g) h1a.ne'
      have hgw : 0 ≤ g + w := by
        rw [hw]
        have hprod : (g + (f - a * g) / (1 + a)) * (1 + a) = f + g := by
          calc
            (g + (f - a * g) / (1 + a)) * (1 + a)
                = g * (1 + a) + (f - a * g) / (1 + a) * (1 + a) := add_mul _ _ _
            _ = g * (1 + a) + (f - a * g) := by rw [hmul]
            _ = f + g := by ring
        exact nonneg_of_mul_nonneg_left (hprod.symm ▸ hfg) h1a
      rw [max_eq_right hgw, hw]
      calc
        (f - a * g) / (1 + a) + a * (g + (f - a * g) / (1 + a))
            = (f - a * g) / (1 + a) * (1 + a) + a * g := by ring
        _ = (f - a * g) + a * g := by rw [hmul]
        _ = f := by ring
  · rw [if_neg hfg]
    have hfg' : f + g < 0 := lt_of_not_ge hfg
    constructor
    · intro hw
      have hgw : g + w ≤ 0 := by
        by_contra hgt
        have hgt' : 0 < g + w := lt_of_not_ge hgt
        rw [max_eq_right hgt'.le] at hw
        have hnonneg : 0 ≤ a * (g + w) := mul_nonneg ha hgt'.le
        linarith
      rw [max_eq_left hgw, mul_zero, add_zero] at hw
      exact hw
    · intro hw
      have hgf : g + f ≤ 0 := by linarith
      rw [hw, max_eq_left hgf]
      ring
