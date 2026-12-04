import OMAStatements.S_mo_486195
import Mathlib

-- Classical: no nonzero square-zero elements; squares are central (e = x*x is idempotent and
-- (e y - e y e)^2 = 0 = (y e - e y e)^2); hence x + x = (x+1)^2 - x^2 - 1 is central;
-- (x+1)^3 = x + 1 gives 3 x^2 + 3 x = 0 so x + x + x is central; finally x = 3x - 2x.

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have h' : ∀ x : R, x * x * x = x := by
    intro x
    have := h x
    rwa [pow_succ, pow_two] at this
  have nil : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    rw [← h' a, ha, zero_mul]
  have sqc : ∀ x y : R, (x * x) * y = y * (x * x) := by
    intro x y
    set e := x * x with he
    have ee : e * e = e := by
      rw [he, show x * x * (x * x) = x * x * x * x by noncomm_ring, h' x]
    have h1 : e * y * e * (e * y) = e * y * (e * y) := by
      rw [show e * y * e * (e * y) = e * y * (e * e) * y by noncomm_ring, ee]; try noncomm_ring
    have h2 : e * y * e * (e * y * e) = e * y * (e * y * e) := by
      rw [show e * y * e * (e * y * e) = e * y * (e * e) * (y * e) by noncomm_ring, ee]; try noncomm_ring
    have h3 : y * e * (e * y * e) = y * e * (y * e) := by
      rw [show y * e * (e * y * e) = y * (e * e) * (y * e) by noncomm_ring, ee]; try noncomm_ring
    have h4 : e * y * e * (e * y * e) = e * y * e * (y * e) := by
      rw [show e * y * e * (e * y * e) = e * y * (e * e) * (y * e) by noncomm_ring, ee]; try noncomm_ring
    have ha : e * y - e * y * e = 0 := by
      apply nil
      have ex : (e * y - e * y * e) * (e * y - e * y * e)
          = e * y * (e * y) - e * y * (e * y * e) - e * y * e * (e * y) + e * y * e * (e * y * e) := by
        noncomm_ring
      rw [ex, h1, h2]; abel
    have hb : y * e - e * y * e = 0 := by
      apply nil
      have ex : (y * e - e * y * e) * (y * e - e * y * e)
          = y * e * (y * e) - y * e * (e * y * e) - e * y * e * (y * e) + e * y * e * (e * y * e) := by
        noncomm_ring
      rw [ex, h3, h4]; abel
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
  have two : ∀ x y : R, (x + x) * y = y * (x + x) := by
    intro x y
    have e1 := sqc (x + 1) y
    have e2 := sqc x y
    have hx : x + x = (x + 1) * (x + 1) - x * x - 1 := by noncomm_ring
    rw [hx, sub_mul, sub_mul, mul_sub, mul_sub, e1, e2, one_mul, mul_one]
  have three : ∀ x y : R, (x + x + x) * y = y * (x + x + x) := by
    intro x y
    have e0 := h' (x + 1)
    have ex : (x + 1) * (x + 1) * (x + 1)
        = x * x * x + (x * x + x * x + x * x) + (x + x + x) + 1 := by noncomm_ring
    rw [ex, h' x] at e0
    have hs : (x * x + x * x + x * x) + (x + x + x) = 0 := by
      have : (x * x + x * x + x * x) + (x + x + x)
          = (x + (x * x + x * x + x * x) + (x + x + x) + 1) - (x + 1) := by abel
      rw [this, e0, sub_self]
    have ht : x + x + x = -(x * x + x * x + x * x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
    have e2 := sqc x y
    rw [ht, neg_mul, mul_neg, add_mul, add_mul, mul_add, mul_add, e2]
  intro x y
  have hx : x = (x + x + x) - (x + x) := by abel
  rw [hx, sub_mul, mul_sub, three x y, two x y]
