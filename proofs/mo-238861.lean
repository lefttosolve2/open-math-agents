import OMAStatements.S_mo_238861
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => ?_, ?_⟩
  · rw [show f y*g x-f x*g y = -(f x*g y-f y*g x) by ring, show y - x = -(x-y) by ring,
      neg_div_neg_eq]
  · have h1 := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have h2 := hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
    have := (h1.mul_const (g a)).sub (h2.const_mul (f a))
    refine this.congr (fun x => ?_)
    simp only [slope_def_field]
    by_cases hx : x = a
    · subst hx; simp
    · have : x - a ≠ 0 := sub_ne_zero.mpr hx
      field_simp
      ring
