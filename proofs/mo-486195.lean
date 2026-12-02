import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h
  have hred : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    have h3 := h a
    rw [pow_succ, pow_two, ha, zero_mul] at h3
    exact h3.symm
  have hidem : ∀ e : R, e * e = e → ∀ r : R, Commute e r := by
    intro e he r
    have hee : ∀ x : R, e * (e * x) = e * x := fun x => by rw [← mul_assoc, he]
    have h1 : e * r - e * r * e = 0 := by
      apply hred
      simp only [sub_mul, mul_sub, mul_assoc, hee]
      abel
    have h2 : r * e - e * r * e = 0 := by
      apply hred
      simp only [sub_mul, mul_sub, mul_assoc, hee]
      abel
    rw [sub_eq_zero] at h1 h2
    exact h1.trans h2.symm
  have c3 : ∀ x : R, x * x * x = x := by
    intro x
    have h3 := h x
    rwa [pow_succ, pow_two] at h3
  have hsq : ∀ x y : R, Commute (x * x) y := by
    intro x y
    refine hidem (x * x) ?_ y
    rw [← mul_assoc, c3]
  have h2x : ∀ x y : R, Commute (x + x) y := by
    intro x y
    have c4 : x * x * (x * x) = x * x := by rw [← mul_assoc, c3]
    have c3' : x * (x * x) = x := by rw [← mul_assoc, c3]
    have e : x + x = (x * x + x) * (x * x + x) - x * x - x * x := by
      rw [add_mul, mul_add, mul_add, c4, c3, c3']
      abel
    rw [e]
    exact ((hsq _ y).sub_left (hsq x y)).sub_left (hsq x y)
  have h3x : ∀ x y : R, Commute (x + x + x) y := by
    intro x y
    have h1 := h (x + 1)
    rw [pow_succ, pow_two] at h1
    have ex : (x + 1) * (x + 1) * (x + 1)
        = x * x * x + (x * x + x * x + x * x) + (x + x + x) + 1 := by noncomm_ring
    rw [ex, c3] at h1
    have e3 : x * x + x * x + x * x + (x + x + x) = 0 := by
      have h0 : x + (x * x + x * x + x * x) + (x + x + x) + 1 - (x + 1) = 0 := sub_eq_zero.mpr h1
      rw [← h0]
      abel
    have e4 : x + x + x = -(x * x + x * x + x * x) := eq_neg_of_add_eq_zero_right e3
    rw [e4]
    exact (((hsq x y).add_left (hsq x y)).add_left (hsq x y)).neg_left
  intro x y
  have ex : x = (x + x + x) - (x + x) := by abel
  have hc : Commute ((x + x + x) - (x + x)) y := (h3x x y).sub_left (h2x x y)
  rw [← ex] at hc
  exact hc.eq
