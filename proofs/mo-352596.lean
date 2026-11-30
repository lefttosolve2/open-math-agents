import OMAStatements.S_mo_352596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 2)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi] at h1
    have hab : a * b = 0 := by linarith
    rcases mul_eq_zero.mp hab with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  · rintro (rfl | rfl) x <;> ring
