import OMAStatements.S_mo_238861
import Mathlib

open OMA.S_mo_238861

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => by
    rw [show f y*g x-f x*g y = -(f x*g y-f y*g x) by ring, show y - x = -(x-y) by ring, neg_div_neg_eq], ?_⟩
  have h1 := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have h2 := hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have h3 := (h1.mul_const (g a)).sub (h2.const_mul (f a))
  exact h3.congr' (Filter.Eventually.of_forall fun x => by simp only [slope_def_field]; ring)
