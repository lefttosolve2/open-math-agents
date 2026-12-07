import OMAStatements.S_mse_448883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_448883.main := by
  constructor
  · intro x y
    constructor
    · intro h
      obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp h
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [Int.cast_zero, mul_zero, zero_mul, zero_add] at hk
          exact_mod_cast hk.symm
        · exfalso
          have hi : Irrational (((2 * k : ℤ) : ℝ) * Real.pi) := irrational_pi.intCast_mul (by omega)
          apply hi.ne_int (y - x)
          push_cast
          linarith
      · exfalso
        have hi : Irrational (((2 * k + 1 : ℤ) : ℝ) * Real.pi) := irrational_pi.intCast_mul (by omega)
        apply hi.ne_int (y + x)
        push_cast
        linarith
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [Int.cast_zero, mul_zero, zero_mul, zero_add] at hk
          left
          exact_mod_cast hk.symm
        · exfalso
          have hi : Irrational (((2 * k : ℤ) : ℝ) * Real.pi) := irrational_pi.intCast_mul (by omega)
          apply hi.ne_int (y - x)
          push_cast
          linarith
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [Int.cast_zero, mul_zero, zero_mul, zero_sub] at hk
          right
          have hxy : (x : ℝ) = -(y : ℝ) := by linarith
          exact_mod_cast hxy
        · exfalso
          have hi : Irrational (((2 * k : ℤ) : ℝ) * Real.pi) := irrational_pi.intCast_mul (by omega)
          apply hi.ne_int (y + x)
          push_cast
          linarith
    · rintro (rfl | rfl)
      · rfl
      · rw [Int.cast_neg, Real.cos_neg]
