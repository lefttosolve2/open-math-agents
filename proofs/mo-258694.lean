import OMAStatements.S_mo_258694
import Mathlib

/-!
Since `126 ^ 21 < 13 ^ 40`, the real power `126 ^ 0.525` is less than 13, so such a prime would lie
in the integer range from 114 to 126, which contains no prime.
-/

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have h3 : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    by_contra hc
    have hc' : (13 : ℝ) ≤ (126 : ℝ) ^ (0.525 : ℝ) := not_lt.mp hc
    have h4 : (13 : ℝ) ^ 40 ≤ ((126 : ℝ) ^ (0.525 : ℝ)) ^ 40 :=
      pow_le_pow_left₀ (by norm_num) hc' 40
    have e : (0.525 : ℝ) * ((40 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_natCast ((126 : ℝ) ^ (0.525 : ℝ)) 40,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 126), e, Real.rpow_natCast] at h4
    norm_num at h4
  have h5 : (113 : ℝ) < p := by linarith
  have h6 : 113 < p := by exact_mod_cast h5
  have h7 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
