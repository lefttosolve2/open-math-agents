import OMAStatements.S_mo_370427
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have h := (mul_divByMonic_eq_iff_isRoot (p := f) (a := x)).mpr hx
    refine ⟨-(f /ₘ (X - C x)).coeff 0, ?_⟩
    conv_lhs => rw [← h]
    rw [mul_coeff_zero]
    simp
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
