import OMAStatements.S_mse_1988842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1988842.main := by
  intro f
  constructor
  · intro h
    have hc : f 1 ≠ 0 := by
      intro h0
      have a1 := h 0 1
      have b1 := h 1 1
      rw [h0] at a1 b1
      simp at a1 b1
      linarith
    have hf : ∀ t, f t = t / f 1 := by
      intro t
      have := h (t / f 1) 1
      rwa [div_mul_cancel₀ t hc, mul_one] at this
    have h2 := h 1 2
    rw [one_mul, hf 2, hf (2 / f 1), one_mul] at h2
    have hc2 : f 1 * f 1 = 1 := by
      rw [div_div, div_eq_iff (mul_ne_zero hc hc)] at h2
      linarith
    rcases mul_self_eq_one_iff.1 hc2 with h1 | h1
    · left
      intro x
      rw [hf x, h1, div_one]
    · right
      intro x
      rw [hf x, h1, div_neg, div_one]
  · rintro (h | h) x y <;> simp [h]
