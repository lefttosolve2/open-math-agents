import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have h3 : ∀ a : R, a * a * a = a := fun a => by rw [← pow_three', h a]
  have hnil : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    rw [← h3 a, ha, zero_mul]
  have hidem : ∀ e : R, e * e = e → ∀ x : R, e * x = x * e := by
    intro e he x
    have he' : ∀ y : R, e * (e * y) = e * y := fun y => by rw [← mul_assoc, he]
    have h1 : e * x - e * x * e = 0 := by
      apply hnil
      have : (e * x - e * x * e) * (e * x - e * x * e) =
          e * x * (e * x) - e * x * (e * x * e) - e * x * e * (e * x) + e * x * e * (e * x * e) := by
        noncomm_ring
      rw [this]
      simp only [mul_assoc, he']
      abel
    have h2 : x * e - e * x * e = 0 := by
      apply hnil
      have : (x * e - e * x * e) * (x * e - e * x * e) =
          x * e * (x * e) - x * e * (e * x * e) - e * x * e * (x * e) + e * x * e * (e * x * e) := by
        noncomm_ring
      rw [this]
      simp only [mul_assoc, he']
      abel
    rw [sub_eq_zero] at h1 h2
    rw [h1, h2]
  have hsq : ∀ a y : R, a * a * y = y * (a * a) := by
    intro a y
    apply hidem
    calc a * a * (a * a) = (a * a * a) * a := by noncomm_ring
    _ = a * a := by rw [h3]
  intro x y
  have k2 : (x + x) * y = y * (x + x) := by
    have e1 : x + x = (x + x * x) * (x + x * x) - x * x - x * x := by
      have : (x + x * x) * (x + x * x) = x * x + x * x * x + x * x * x + (x * x * x) * x := by
        noncomm_ring
      rw [this, h3]
      abel
    rw [e1]
    simp only [sub_mul, mul_sub, hsq]
  have k3 : (x + x + x) * y = y * (x + x + x) := by
    have e2 : x + x + x = -(x * x + x * x + x * x) := by
      have hx := h (x + 1)
      have ex : (x + 1) ^ 3 = x * x * x + (x * x + x * x + x * x) + (x + x + x) + 1 := by
        noncomm_ring
      rw [ex, h3] at hx
      have : (x * x + x * x + x * x) + (x + x + x) = 0 := by
        calc (x * x + x * x + x * x) + (x + x + x)
            = (x + (x * x + x * x + x * x) + (x + x + x) + 1) - (x + 1) := by abel
        _ = 0 := by rw [hx, sub_self]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact this
    rw [e2]
    simp only [neg_mul, mul_neg, add_mul, mul_add, hsq]
  calc x * y = (x + x + x) * y - (x + x) * y := by noncomm_ring
  _ = y * (x + x + x) - y * (x + x) := by rw [k3, k2]
  _ = y * x := by noncomm_ring
