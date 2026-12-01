import OMAStatements.S_mo_433249
import Mathlib

-- With d the loop value, the bracket is one dimensional iff d^2 = 1: the basis pairing
-- (0,1) must be c times (1,0), giving d = c d^2 and d^2 = c d. Since
-- d^2 - 1 = (a^8 + a^4 + 1) / a^4 and a^12 - 1 = (a^4 - 1)(a^8 + a^4 + 1), this is
-- a^12 = 1 with a^4 different from 1.

namespace OMA.P_mo_433249

open OMA.S_mo_433249

theorem oneDim_iff (a : ℂ) : oneDimensional a ↔ loopValue a ^ 2 = 1 := by
  set d := loopValue a with hd
  unfold oneDimensional closureBracket
  rw [← hd]
  constructor
  · rintro ⟨⟨u, v, huv⟩, c, hc⟩
    have hd0 : d ≠ 0 := by
      intro h; apply huv; rw [h]; ring
    have h1 := hc 0 1 1 0
    have h2 := hc 0 1 0 1
    simp only [zero_mul, zero_add, one_mul, mul_zero, add_zero, mul_one] at h1 h2
    have hcd : c = d := by
      have : d * (d - c) = 0 := by linear_combination h2
      have := (mul_eq_zero.mp this).resolve_left hd0
      linear_combination -this
    rw [hcd] at h1
    have : d * (d ^ 2 - 1) = 0 := by linear_combination -h1
    have := (mul_eq_zero.mp this).resolve_left hd0
    linear_combination this
  · intro h
    refine ⟨⟨1, 0, ?_⟩, d, ?_⟩
    · intro h0
      have : d ^ 2 = 0 := by linear_combination h0
      rw [h] at this; exact one_ne_zero this
    · intro x y u v
      linear_combination (-(y * u * d)) * h

theorem sq_iff (a : ℂ) (ha : a ≠ 0) : loopValue a ^ 2 = 1 ↔ a ^ 12 = 1 ∧ a ^ 4 ≠ 1 := by
  have h4 : a ^ 4 ≠ 0 := pow_ne_zero _ ha
  have key : loopValue a ^ 2 - 1 = (a ^ 8 + a ^ 4 + 1) / a ^ 4 := by
    unfold loopValue
    field_simp
    ring
  constructor
  · intro h
    have h0 : (a ^ 8 + a ^ 4 + 1) / a ^ 4 = 0 := by rw [← key, h]; ring
    have h8 : a ^ 8 + a ^ 4 + 1 = 0 := by
      rcases div_eq_zero_iff.mp h0 with h' | h'
      · exact h'
      · exact absurd h' h4
    refine ⟨by linear_combination (a ^ 4 - 1) * h8, ?_⟩
    intro h1
    have : a ^ 8 = 1 := by
      have : a ^ 8 = (a ^ 4) ^ 2 := by ring
      rw [this, h1]; ring
    rw [this, h1] at h8
    norm_num at h8
  · rintro ⟨h12, h1⟩
    have hprod : (a ^ 4 - 1) * (a ^ 8 + a ^ 4 + 1) = 0 := by linear_combination h12
    have h8 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h1)
    have : loopValue a ^ 2 - 1 = 0 := by rw [key, h8, zero_div]
    linear_combination this

end OMA.P_mo_433249

theorem OMA.solution : type_of% @OMA.S_mo_433249.main := by
  intro a ha
  rw [OMA.P_mo_433249.oneDim_iff, OMA.P_mo_433249.sq_iff a ha]
