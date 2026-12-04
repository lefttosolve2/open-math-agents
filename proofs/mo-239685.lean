import OMAStatements.S_mo_239685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hz hβ x y z
  have key : ∀ a b c : R,
      h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ (β a b) c, mul_sub, ← mul_assoc h (β a b) c, hβ a b,
      ← mul_assoc h c (β a b), hc c, mul_assoc c h (β a b), hβ a b]
  apply hz
  apply hz
  simp only [mul_add]
  rw [key, key, key]
  noncomm_ring
