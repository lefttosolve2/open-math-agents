import OMAStatements.S_mo_280908
import Mathlib

/-!
# Swapping the first two points inverts the cross-ratio

The two cross-ratios are reciprocal fractions with nonzero numerators and denominators.
-/

open OMA.S_mo_280908 in
theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  have h1 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h2 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  unfold cr
  field_simp
