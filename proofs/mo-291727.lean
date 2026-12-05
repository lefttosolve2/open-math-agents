import OMAStatements.S_mo_291727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ hR hprod htend x c
  have hc : c = fun p => (Zp p 2)⁻¹ := by
    funext p
    have e1 := h1 p
    have e2 := h2 p
    simp only [c, x]
    field_simp
  have hP : HasProd c (Z 2)⁻¹ := by
    rw [hc]
    exact hprod.inv₀ hZ
  have ht : (∏' p, c p) = (Z 2)⁻¹ := hP.tprod_eq
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [ht, div_eq_mul_inv]
  · rw [ht]
    refine (htend.mul_const (Z 2)⁻¹).congr ?_
    intro s
    rw [div_eq_mul_inv, mul_assoc]
  · intro p
    have hx : x p ≠ 0 := div_ne_zero (h1 p) (h2 p)
    constructor
    · intro h
      have h' : (Zp p 1)⁻¹ * x p = 1 * x p := by
        rw [one_mul]
        exact h
      have h3 := mul_right_cancel₀ hx h'
      exact inv_eq_one.mp h3
    · intro h
      show (Zp p 1)⁻¹ * x p = x p
      rw [h, inv_one, one_mul]
