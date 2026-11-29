import OMAStatements.S_mo_203497
import Mathlib

open OMA.S_mo_203497

theorem OMA.solution : type_of% @OMA.S_mo_203497.main := by
  rintro ⟨W, hW⟩
  let x : S1 := ⟨(1, 0), by norm_num⟩
  let y : S1 := ⟨(-1, 0), by norm_num⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases hm : W x y t with ⟨⟨a, b⟩, hab⟩
  have hx : 0 ≤ a := Real.arccos_le_pi_div_two.mp (by
    have h := hW x y t x
    simp only [arcDist, x, y, t, hm, Subtype.coe_mk, one_mul, zero_mul, add_zero, mul_neg,
      Real.arccos_one, Real.arccos_neg_one] at h
    linarith)
  have hy : 0 ≤ -a := Real.arccos_le_pi_div_two.mp (by
    have h := hW x y t y
    simp only [arcDist, x, y, t, hm, Subtype.coe_mk, neg_mul, one_mul, zero_mul, add_zero,
      neg_neg, Real.arccos_one, Real.arccos_neg_one] at h
    linarith)
  have ha : a = 0 := by linarith
  have hb : b * b = 1 := by rw [ha, sq, sq] at hab; linarith
  have hu := hW x y t ⟨(0, -b), by rw [← hb]; ring⟩
  simp only [arcDist, x, y, t, hm, Subtype.coe_mk, zero_mul, mul_zero, zero_add, add_zero,
    neg_mul, hb, Real.arccos_neg_one, Real.arccos_zero] at hu
  linarith [Real.pi_pos]
