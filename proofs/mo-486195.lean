import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have h3 : ∀ a : R, a * (a * a) = a := by
    intro a; have := h a; rwa [pow_three] at this
  have red : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha; have := h3 a; rw [ha, mul_zero] at this; exact this.symm
  have cent : ∀ e : R, e * e = e → ∀ z : R, e * z = z * e := by
    intro e he z
    have he' : ∀ w : R, e * (e * w) = e * w := fun w => by rw [← mul_assoc, he]
    have k1 : e * z - e * z * e = 0 := by
      apply red
      simp only [sub_mul, mul_sub, mul_assoc, he']
      abel
    have k2 : z * e - e * z * e = 0 := by
      apply red
      simp only [sub_mul, mul_sub, mul_assoc, he']
      abel
    rw [sub_eq_zero] at k1 k2
    rw [k1, k2]
  intro x
  have hsq : ∀ a : R, ∀ y : R, a * a * y = y * (a * a) := by
    intro a y
    apply cent
    rw [mul_assoc, h3]
  have C2 : ∀ y : R, (x + x) * y = y * (x + x) := by
    intro y
    have e : x + x = (x + x * x) * (x + x * x) - (x * x + x * x) := by
      have h3' : x * x * x = x := by rw [mul_assoc, h3]
      have h4 : x * x * (x * x) = x * x := by rw [mul_assoc, h3]
      simp only [add_mul, mul_add, h3, h3', h4]
      abel
    rw [e, sub_mul, mul_sub, hsq (x + x * x) y, add_mul (x * x) (x * x) y,
      mul_add y (x * x) (x * x), hsq x y]
  have C3 : ∀ y : R, (x + x + x) * y = y * (x + x + x) := by
    intro y
    have h4 := h (x + 1)
    rw [pow_three] at h4
    have ex : (x + 1) * ((x + 1) * (x + 1)) =
        x * (x * x) + (x * x + x * x + x * x) + (x + x + x) + 1 := by noncomm_ring
    rw [ex, h3] at h4
    have h5 : x + x + x = -(x * x + x * x + x * x) := by
      calc x + x + x = (x + (x * x + x * x + x * x) + (x + x + x) + 1) - (x + 1)
            - (x * x + x * x + x * x) := by abel
        _ = (x + 1) - (x + 1) - (x * x + x * x + x * x) := by rw [h4]
        _ = -(x * x + x * x + x * x) := by abel
    rw [h5]
    simp only [neg_mul, mul_neg, add_mul, mul_add, hsq]
  intro y
  have e : x = (x + x + x) - (x + x) := by abel
  rw [e]
  simp only [sub_mul, mul_sub, C2, C3]
