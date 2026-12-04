import OMAStatements.S_arxiv_2607_08473
import Mathlib

open OMA.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have ax : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have ay : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have az : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have bx : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have byy : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have bz : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z)
      = (x - 1) * (z - 1) / (1 - y) := by
    field_simp
  have h2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z)
      = (1 - y) / (x * y ^ 2 * z * ((x - 1) * (z - 1))) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · unfold m007EdgeEquations
    rw [h3, h2]
    constructor
    · rintro ⟨e1, _, e3⟩
      refine ⟨e1, ?_⟩
      rw [div_eq_one_iff_eq byy] at e3
      linear_combination e3
    · rintro ⟨e1, e2⟩
      have hr : (x - 1) * (z - 1) = 1 - y := by linear_combination e2
      refine ⟨e1, ?_, ?_⟩
      · rw [e1, one_mul, hr, div_self byy]
      · rw [hr, div_self byy]
  · intro e1 e2 a b L1 L2 L3
    have hb : b = -(a * (2 * x * z)) := by linear_combination L2
    subst hb
    by_contra hab
    have ha : a ≠ 0 := by
      intro ha; apply hab; subst ha; simp
    have m1 : y * z = 2 * x * z * (z - 1) := by
      have : a * (y * z - 2 * x * z * (z - 1)) = 0 := by linear_combination L1
      have := (mul_eq_zero.mp this).resolve_left ha
      linear_combination this
    have m3 : x * y = 2 * x * z * (x - 1) := by
      have : a * (x * y - 2 * x * z * (x - 1)) = 0 := by linear_combination L3
      have := (mul_eq_zero.mp this).resolve_left ha
      linear_combination this
    have y1 : y = 2 * x * (z - 1) := by
      have : z * (y - 2 * x * (z - 1)) = 0 := by linear_combination m1
      have := (mul_eq_zero.mp this).resolve_left hz
      linear_combination this
    have y3 : y = 2 * z * (x - 1) := by
      have : x * (y - 2 * z * (x - 1)) = 0 := by linear_combination m3
      have := (mul_eq_zero.mp this).resolve_left hx
      linear_combination this
    have hxz : x = z := by linear_combination (y1 - y3) / 2
    subst hxz
    have hx43 : x = 4 / 3 := by
      have : x * (3 * x - 4) = 0 := by linear_combination e2 - y1
      have := (mul_eq_zero.mp this).resolve_left hx
      linear_combination this / 3
    subst hx43
    have hy : y = 8 / 9 := by linear_combination y1
    subst hy
    norm_num at e1
