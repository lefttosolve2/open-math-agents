import OMAStatements.S_arxiv_2607_08473
import Mathlib

open OMA.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hy1' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hx1'' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hz1'' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have e3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) =
      (x - 1) * (z - 1) / (1 - y) := by field_simp
  have e2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) =
      (1 - y) / (x * y ^ 2 * z * ((1 - x) * (1 - z))) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · unfold m007EdgeEquations
    rw [e2, e3]
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_⟩
      rw [div_eq_one_iff_eq hy1'] at h3
      linear_combination h3
    · rintro ⟨h1, h⟩
      refine ⟨h1, ?_, ?_⟩
      · rw [h1, one_mul, div_eq_one_iff_eq (mul_ne_zero hx1' hz1')]
        linear_combination -h
      · rw [div_eq_one_iff_eq hy1']
        linear_combination h
  · intro h1 h a b ha hb hc
    have hb' : b = -(a * (2 * x * z)) := by linear_combination hb
    subst hb'
    by_contra hab
    have ha0 : a ≠ 0 := by
      intro h0; apply hab; simp [h0]
    have k1 : y = 2 * x * (z - 1) := by
      have : a * z * (y - 2 * x * (z - 1)) = 0 := by linear_combination ha
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (mul_ne_zero ha0 hz)
      · linear_combination h'
    have k2 : y = 2 * z * (x - 1) := by
      have : a * x * (y - 2 * z * (x - 1)) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (mul_ne_zero ha0 hx)
      · linear_combination h'
    have hxz : x = z := by linear_combination (k1 - k2) / 2
    subst hxz
    have hx43 : x = 4 / 3 := by
      have : x * (3 * x - 4) = 0 := by linear_combination h - k1
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hx
      · linear_combination h' / 3
    subst hx43
    rw [k1] at h1
    norm_num at h1
