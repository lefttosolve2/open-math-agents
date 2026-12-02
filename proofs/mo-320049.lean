import OMAStatements.S_mo_320049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  have cancel : ∀ a b : R, a + a = b + b → a = b := fun a b h => hinj h
  constructor
  · rintro ⟨h1, h2⟩ x y
    have he : τ (x + τ x) = x + τ x := by rw [map_add, hτ]; abel
    have ho : τ (x - τ x) = -(x - τ x) := by rw [map_sub, hτ]; abel
    have he' : τ (y + τ y) = y + τ y := by rw [map_add, hτ]; abel
    have ho' : τ (y - τ y) = -(y - τ y) := by rw [map_sub, hτ]; abel
    have c1 := h1 (x + τ x) (y + τ y) he
    have c2 := h1 (x + τ x) (y - τ y) he
    have c3 := h1 (y + τ y) (x - τ x) he'
    have c4 := h2 (x - τ x) (y - τ y) ho ho'
    have c4' : (y - τ y) * (x - τ x) = -((x - τ x) * (y - τ y)) := by rw [c4, neg_neg]
    apply cancel
    have key : (x * y - y * x) + (x * y - y * x) + ((x * y - y * x) + (x * y - y * x)) =
        ((x + τ x) * (y + τ y) - (y + τ y) * (x + τ x)) +
        ((x + τ x) * (y - τ y) - (y - τ y) * (x + τ x)) +
        ((x - τ x) * (y + τ y) - (y + τ y) * (x - τ x)) +
        ((x - τ x) * (y - τ y) - (y - τ y) * (x - τ x)) := by noncomm_ring
    rw [key, c1, c2, c3, c4']
    abel
  · intro hI
    constructor
    · intro x y hx
      have h := hI x y
      rw [hx, sub_self, zero_mul] at h
      have h0 : x * y - y * x = 0 := cancel _ _ (by rw [h, add_zero])
      exact sub_eq_zero.mp h0
    · intro x y hx hy
      have h := hI x y
      rw [hx, hy] at h
      have h1 : (x * y + y * x) + (x * y + y * x) =
          (x - -x) * (y - -y) - ((x * y - y * x) + (x * y - y * x)) := by noncomm_ring
      rw [← h, sub_self] at h1
      have h0 : x * y + y * x = 0 := cancel _ _ (by rw [h1, add_zero])
      exact eq_neg_of_add_eq_zero_left h0
