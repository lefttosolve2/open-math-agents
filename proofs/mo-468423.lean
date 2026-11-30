import OMAStatements.S_mo_468423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hinv
  -- e 1 = 1
  have h1 : e 1 = 1 := by
    obtain ⟨u, hu⟩ := e.surjective 1
    have := hmul u 1
    rw [mul_one, hu, one_mul] at this
    exact this.symm
  -- e 0 = 0
  have h0 : e 0 = 0 := by
    have := hinv 1
    rw [sub_self, h1, sub_self] at this
    exact this
  have hne : ∀ x, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    apply hx
    apply e.injective
    rw [h, h0]
  have hinvx : ∀ x, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    have h := hmul x x⁻¹
    rw [mul_inv_cancel₀ hx, h1] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)
  -- subtraction for nonzero x
  have hsub : ∀ x y, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have hxy : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, mul_inv_cancel_left₀ hx]
    rw [hxy, hmul, hinv, hmul, hinvx x hx, mul_sub, mul_one,
      mul_inv_cancel_left₀ (hne x hx)]
  -- negation
  have hneg : ∀ y, e (-y) = -e y := by
    intro y
    by_contra hc
    obtain ⟨x, hx⟩ := e.surjective (e (-y) + e y)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, h0] at hx
      apply hc
      exact eq_neg_of_add_eq_zero_left hx.symm
    have h2 : e (x - y) = e (-y) := by
      rw [hsub x y hx0, hx, add_sub_cancel_right]
    have h3 := e.injective h2
    apply hx0
    have : x = x - y + y := by abel
    rw [this, h3, neg_add_cancel]
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add, h0, zero_add]
  · have : x + y = x - -y := by rw [sub_neg_eq_add]
    rw [this, hsub x (-y) hx, hneg, sub_neg_eq_add]
