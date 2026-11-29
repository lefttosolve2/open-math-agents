import OMAStatements.S_oeis_a260040
import Mathlib

namespace OMA.Helpers
open OMA.S_oeis_a260040

theorem fs (n : ℕ) : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem b0 (m : ℕ) : b m 0 = 1 := by
  have h := fs m
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((m + 2).factorial : ℚ) ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  unfold b
  simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  rw [h]
  push_cast
  field_simp

theorem b1 (m : ℕ) : b m 1 = ((m : ℚ) + 1) * ((m : ℚ) + 4) / 2 := by
  have e1 : 2 * 1 + m = m + 2 := by ring
  have e2 : 2 * 1 + m + 2 = m + 3 + 1 := by ring
  have e3 : 1 + m + 2 = m + 2 + 1 := by ring
  have e4 : 1 + m + 1 = m + 2 := by ring
  have g : (1 + 1).factorial = 2 := rfl
  have f3 := fs (m + 2)
  have f4 := fs (m + 3)
  have h2 : ((m + 2).factorial : ℚ) ≠ 0 := by positivity
  have hm3 : (m : ℚ) + 3 ≠ 0 := by positivity
  unfold b
  rw [e2, e1, e3, e4, g, Nat.factorial_one, f4, f3]
  push_cast
  field_simp
  ring

theorem b2 (m : ℕ) :
    b m 2 = ((m : ℚ) + 1) * ((m : ℚ) + 4) * ((m : ℚ) + 5) * ((m : ℚ) + 6) / 12 := by
  have e1 : 2 * 2 + m = m + 3 + 1 := by ring
  have e2 : 2 * 2 + m + 2 = m + 5 + 1 := by ring
  have e3 : 2 + m + 2 = m + 3 + 1 := by ring
  have e4 : 2 + m + 1 = m + 3 := by ring
  have g2 : Nat.factorial 2 = 2 := rfl
  have g3 : (2 + 1).factorial = 6 := rfl
  have f4 := fs (m + 3)
  have f5 := fs (m + 4)
  have f6 := fs (m + 5)
  have h3 : ((m + 3).factorial : ℚ) ≠ 0 := by positivity
  have hm4 : (m : ℚ) + 4 ≠ 0 := by positivity
  unfold b
  rw [e2, e1, e3, e4, g2, g3, f6, f5, f4]
  push_cast
  field_simp
  ring

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a260040 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260040.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    unfold T A260039
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show 2 - 1 - 0 = 1 from rfl, show 2 - 1 - 1 = 0 from rfl, b0, b1]
    push_cast
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    unfold T A260039
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [show 3 - 1 - 0 = 2 from rfl, show 3 - 1 - 1 = 1 from rfl,
      show 3 - 1 - 2 = 0 from rfl, b0, b1, b2]
    push_cast
    field_simp
    ring
