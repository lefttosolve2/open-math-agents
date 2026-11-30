import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.mo471711_L1 {K : Type} [DivisionRing K] (x y z u : K) (hy : y ≠ 0) :
    x * u + y * -(y⁻¹ * x * u + y⁻¹ * z) + z = 0 := by
  simp only [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  abel

theorem OMA.mo471711_L2 {K : Type} [DivisionRing K] (x y z u v : K) (hx : x ≠ 0)
    (h : x * u + y * v + z = 0) : x⁻¹ * y * v = -(u + x⁻¹ * z) := by
  have h' : x⁻¹ * (x * u + y * v + z) = 0 := by rw [h, mul_zero]
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hx, one_mul] at h'
  apply eq_neg_of_add_eq_zero_left
  rw [← h']
  abel

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ hA hC
  simp only [mul_one]
  set A := y₂⁻¹ * x₂ - y₁⁻¹ * x₁ with hAdef
  set B := y₂⁻¹ * z₂ - y₁⁻¹ * z₁ with hBdef
  set C := x₂⁻¹ * y₂ - x₁⁻¹ * y₁ with hCdef
  set D := x₂⁻¹ * z₂ - x₁⁻¹ * z₁ with hDdef
  set u := -(A⁻¹ * B) with hudef
  set v := -(C⁻¹ * D) with hvdef
  have hu : A * u = -B := by rw [hudef, mul_neg, mul_inv_cancel_left₀ hA]
  have hv : C * v = -D := by rw [hvdef, mul_neg, mul_inv_cancel_left₀ hC]
  set s := y₁⁻¹ * x₁ * u + y₁⁻¹ * z₁ with hsdef
  have hs2 : y₂⁻¹ * x₂ * u + y₂⁻¹ * z₂ = s := by
    have h1 := hu
    rw [hAdef, hBdef, sub_mul, neg_sub] at h1
    rw [show y₂⁻¹ * x₂ * u = (y₂⁻¹ * x₂ * u - y₁⁻¹ * x₁ * u) + y₁⁻¹ * x₁ * u by abel, h1, hsdef]
    abel
  have e1 : x₁ * u + y₁ * -s + z₁ = 0 := OMA.mo471711_L1 x₁ y₁ z₁ u hy₁
  have e2 : x₂ * u + y₂ * -s + z₂ = 0 := by
    rw [← hs2]; exact OMA.mo471711_L1 x₂ y₂ z₂ u hy₂
  have g1 := OMA.mo471711_L2 x₁ y₁ z₁ u (-s) hx₁ e1
  have g2 := OMA.mo471711_L2 x₂ y₂ z₂ u (-s) hx₂ e2
  have hCs : C * -s = -D := by
    rw [hCdef, hDdef, sub_mul, g2, g1]
    abel
  have hsv : -s = v := mul_left_cancel₀ hC (hCs.trans hv.symm)
  rw [← hsv]
  exact ⟨e1, e2⟩
