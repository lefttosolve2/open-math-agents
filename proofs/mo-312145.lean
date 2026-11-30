import OMAStatements.S_mo_312145
import Mathlib

/-! The post's example: ∑ T^k times 1 - T is 1, and its coefficient of T is 1, which is not nilpotent. -/

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  refine ⟨PowerSeries.mk 1, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mk_one_mul_one_sub_eq_one A
  · intro h
    have h1 := h 1 le_rfl
    rw [PowerSeries.coeff_mk, Pi.one_apply] at h1
    exact not_isNilpotent_one h1
