import OMAStatements.S_mo_486195
import Mathlib

namespace OMA486195

variable {R : Type} [Ring R]

/-- The hypothesis in product form. -/
theorem cube (h : ∀ x : R, x ^ 3 = x) (x : R) : x * x * x = x := by
  have h1 := h x
  rw [pow_succ, pow_two] at h1
  exact h1

/-- There are no nonzero square-zero elements. -/
theorem sqz (h3 : ∀ x : R, x * x * x = x) (z : R) (hz : z * z = 0) : z = 0 := by
  calc z = z * z * z := (h3 z).symm
    _ = 0 := by rw [hz, zero_mul]

/-- Every idempotent is central. -/
theorem idem_central (h3 : ∀ x : R, x * x * x = x) (e x : R) (he : e * e = e) :
    e * x = x * e := by
  have hz : (e * x - e * x * e) * (e * x - e * x * e) = 0 := by
    have h1 : (e * x - e * x * e) * (e * x - e * x * e)
        = e * x * (e * x) - e * x * (e * x) * e - e * x * (e * e) * x
          + e * x * (e * e) * (x * e) := by noncomm_ring
    rw [h1, he]; noncomm_ring
  have hw : (x * e - e * x * e) * (x * e - e * x * e) = 0 := by
    have h1 : (x * e - e * x * e) * (x * e - e * x * e)
        = x * e * (x * e) - x * (e * e) * (x * e) - e * x * e * (x * e)
          + e * x * (e * e) * (x * e) := by noncomm_ring
    rw [h1, he]; noncomm_ring
  have a1 : e * x = e * x * e := sub_eq_zero.mp (sqz h3 _ hz)
  have a2 : x * e = e * x * e := sub_eq_zero.mp (sqz h3 _ hw)
  exact a1.trans a2.symm

/-- Squares are idempotent, hence central. -/
theorem sq_central (h3 : ∀ x : R, x * x * x = x) (x y : R) : x * x * y = y * (x * x) := by
  apply idem_central h3
  calc x * x * (x * x) = x * x * x * x := (mul_assoc (x * x) x x).symm
    _ = x * x := by rw [h3]

/-- `2 x` is central. -/
theorem two_central (h3 : ∀ x : R, x * x * x = x) (x y : R) : (x + x) * y = y * (x + x) := by
  calc (x + x) * y = (x + 1) * (x + 1) * y - x * x * y - y := by noncomm_ring
    _ = y * ((x + 1) * (x + 1)) - y * (x * x) - y := by
        rw [sq_central h3 (x + 1) y, sq_central h3 x y]
    _ = y * (x + x) := by noncomm_ring

/-- `3 x` is central. -/
theorem three_central (h3 : ∀ x : R, x * x * x = x) (x y : R) :
    (x + x + x) * y = y * (x + x + x) := by
  have e1 : (x * x + x) * (x * x + x) * (x * x + x)
      = (x * x * x) * (x * x * x)
        + ((x * x * x) * x * x + (x * x * x) * x * x + (x * x * x) * x * x)
        + ((x * x * x) * x + (x * x * x) * x + (x * x * x) * x) + x * x * x := by
    noncomm_ring
  have e2 := h3 (x * x + x)
  rw [e1] at e2
  simp only [h3] at e2
  have e6 : (x + x + x + (x * x + x * x + x * x)) + (x * x + x)
      = x * x + (x + x + x) + (x * x + x * x + x * x) + x := by abel
  have e4 : (x + x + x + (x * x + x * x + x * x)) + (x * x + x) = x * x + x :=
    e6.trans e2
  have e5 : x + x + x + (x * x + x * x + x * x) = 0 := by simpa using e4
  have e3 : x + x + x = -(x * x + x * x + x * x) := eq_neg_of_add_eq_zero_left e5
  calc (x + x + x) * y = -(x * x * y + x * x * y + x * x * y) := by rw [e3]; noncomm_ring
    _ = -(y * (x * x) + y * (x * x) + y * (x * x)) := by rw [sq_central h3 x y]
    _ = y * (x + x + x) := by rw [e3]; noncomm_ring

end OMA486195

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have h3 : ∀ x : R, x * x * x = x := OMA486195.cube h
  calc x * y = (x + x + x) * y - (x + x) * y := by noncomm_ring
    _ = y * (x + x + x) - y * (x + x) := by
        rw [OMA486195.three_central h3 x y, OMA486195.two_central h3 x y]
    _ = y * x := by noncomm_ring
