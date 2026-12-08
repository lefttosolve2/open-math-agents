import OMAStatements.S_mse_335081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_335081.main := by
  intro f
  constructor
  · intro h
    have inj : ∀ a b, f a = f b → a = b := by
      intro a b hab
      have h1 := h 0 a
      have h2 := h 0 b
      rw [hab] at h1
      linarith
    have hc : f 0 = 0 := by
      have h00 := h 0 0
      simp only [zero_add, add_zero] at h00
      exact inj _ _ h00
    have hff : ∀ n, f (f n) = n := by
      intro n
      have := h 0 n
      simpa [hc] using this
    have hadd : ∀ m n, f (m + n) = f m + f n := by
      intro m n
      have := h m (f n)
      rw [hff] at this
      exact this
    have hlin : ∀ n, f n = n * f 1 := by
      intro n
      induction n using Int.induction_on with
      | zero => simp [hc]
      | succ k ih =>
        rw [hadd, ih]
        ring
      | pred k ih =>
        have := hadd (-(k : ℤ) - 1) 1
        rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at this
        linear_combination -this
    have h1 : (f 1 - 1) * (f 1 + 1) = 0 := by
      have := hff 1
      rw [hlin (f 1)] at this
      linear_combination this
    rcases mul_eq_zero.mp h1 with e | e
    · left
      intro n
      rw [hlin n, show f 1 = 1 by linarith]
      ring
    · right
      intro n
      rw [hlin n, show f 1 = -1 by linarith]
      ring
  · rintro (h | h) m n <;> simp only [h] <;> ring
