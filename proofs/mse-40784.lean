import OMAStatements.S_mse_40784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_40784.main := by
  intro R S _ _ _ f hr s
  obtain ⟨r, hr⟩ := hr
  have he : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
  have hne : f 1 ≠ 0 := by
    intro h0
    apply hr
    rw [← mul_one r, map_mul, h0, mul_zero]
  constructor
  · have h1 : f 1 * (f 1 * s - s) = 0 := by rw [mul_sub, ← mul_assoc, he, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hne
    · exact sub_eq_zero.mp h
  · have h1 : (s * f 1 - s) * f 1 = 0 := by rw [sub_mul, mul_assoc, he, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
