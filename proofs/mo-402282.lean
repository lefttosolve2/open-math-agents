import OMAStatements.S_mo_402282
import Mathlib

-- Proof against a statement another account has sent (pull request 137305); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402282.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have he : Even (4 * m) := ⟨2 * m, by omega⟩
  constructor
  · intro h
    have hX : (x ^ m) ^ 4 + (y ^ m) ^ 4 = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 4]
      exact h
    have key : x ^ m = 0 ∨ y ^ m = 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨hx0, hy0⟩ := hc
      set X := x ^ m
      set Y := y ^ m
      have hXn : X.num ≠ 0 := Rat.num_ne_zero.mpr hx0
      have hYn : Y.num ≠ 0 := Rat.num_ne_zero.mpr hy0
      have hXd : (X.den : ℤ) ≠ 0 := by exact_mod_cast X.den_nz
      have hYd : (Y.den : ℤ) ≠ 0 := by exact_mod_cast Y.den_nz
      have hq : ((X.num * Y.den : ℤ) : ℚ) ^ 4 + ((Y.num * X.den : ℤ) : ℚ) ^ 4
          = (((X.den * Y.den : ℤ) ^ 2 : ℤ) : ℚ) ^ 2 := by
        push_cast
        rw [← Rat.mul_den_eq_num X, ← Rat.mul_den_eq_num Y]
        have : (X * X.den * Y.den) ^ 4 + (Y * Y.den * X.den) ^ 4
            = ((X.den : ℚ) * Y.den) ^ 4 * (X ^ 4 + Y ^ 4) := by ring
        rw [this, hX]
        ring
      have hz : (X.num * Y.den) ^ 4 + (Y.num * X.den) ^ 4 = ((X.den * Y.den : ℤ) ^ 2) ^ 2 := by
        exact_mod_cast hq
      exact not_fermat_42 (mul_ne_zero hXn hYd) (mul_ne_zero hYn hXd) hz
    rcases key with h0 | h0
    · have hx : x = 0 := pow_eq_zero_iff (by omega) |>.mp h0
      subst hx
      rw [zero_pow (by omega), zero_add] at h
      have habs : |y| ^ (4 * m) = 1 := by rw [pow_abs, h, abs_one]
      have h1 : |y| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg y) (by omega)).mp habs
      left
      exact ⟨rfl, (abs_eq zero_le_one).mp h1⟩
    · have hy : y = 0 := pow_eq_zero_iff (by omega) |>.mp h0
      subst hy
      rw [zero_pow (by omega), add_zero] at h
      have habs : |x| ^ (4 * m) = 1 := by rw [pow_abs, h, abs_one]
      have h1 : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) (by omega)).mp habs
      right
      exact ⟨rfl, (abs_eq zero_le_one).mp h1⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      simp [he.neg_one_pow, zero_pow (show 4 * m ≠ 0 by omega)]
