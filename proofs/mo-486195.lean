import OMAStatements.S_mo_486195
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have hnil : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    rw [← h a, pow_succ, pow_two, ha, zero_mul]
  have hidem : ∀ e : R, e * e = e → ∀ r : R, e * r = r * e := by
    intro e he r
    have he' : ∀ x : R, e * (e * x) = e * x := fun x => by rw [← mul_assoc, he]
    have h1 : (e * r - e * r * e) * (e * r - e * r * e) = 0 := by
      simp only [mul_sub, sub_mul, mul_assoc, he, he']
      abel
    have h2 : (r * e - e * r * e) * (r * e - e * r * e) = 0 := by
      simp only [mul_sub, sub_mul, mul_assoc, he, he']
      abel
    have a1 := sub_eq_zero.1 (hnil _ h1)
    have a2 := sub_eq_zero.1 (hnil _ h2)
    rw [a1, a2]
  have hsq : ∀ a r : R, (a * a) * r = r * (a * a) := by
    intro a r
    apply hidem
    calc a * a * (a * a) = a * (a * a * a) := by simp only [mul_assoc]
      _ = a * a := by rw [show a * a * a = a ^ 3 by rw [pow_succ, pow_two], h a]
  have h2 : ∀ a r : R, (2 * a) * r = r * (2 * a) := by
    intro a r
    have e1 := hsq (a + 1) r
    have e2 := hsq a r
    have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by noncomm_ring
    rw [this] at e1
    simp only [add_mul, mul_add, one_mul, mul_one] at e1
    rw [e2] at e1
    exact add_left_cancel (add_right_cancel e1)
  have h3 : ∀ a r : R, (3 * a) * r = r * (3 * a) := by
    intro a r
    have e := h (a + 1)
    have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * (a * a) + 3 * a + 1 := by noncomm_ring
    rw [hexp, h a] at e
    have h0 : 3 * (a * a) + 3 * a = 0 := by
      calc 3 * (a * a) + 3 * a = (a + 3 * (a * a) + 3 * a + 1) - (a + 1) := by abel
        _ = 0 := by rw [e, sub_self]
    have e3 : 3 * a = -(3 * (a * a)) := by
      rw [add_comm] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [e3, neg_mul, mul_neg]
    congr 1
    rw [mul_assoc, hsq a r, ← mul_assoc]
    noncomm_ring
  intro x y
  have : x = 3 * x - 2 * x := by noncomm_ring
  rw [this, sub_mul, mul_sub, h3, h2]
