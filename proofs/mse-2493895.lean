import OMAStatements.S_mse_2493895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2493895.main := by
  rintro ⟨g, _, hg⟩
  obtain ⟨a, ha⟩ := hg 1 ⟨1, 0, by norm_num⟩
  obtain ⟨k, hk⟩ := hg (1 / 2 ^ a.natAbs) ⟨1, a.natAbs, by rw [zpow_natCast, Int.cast_one]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h2 : (2 : ℚ) ^ a.natAbs ≠ 0 := by positivity
  have h3 : (a : ℚ) / 2 ^ a.natAbs = k := by
    rw [div_eq_mul_one_div, hk]
    linear_combination -(k : ℚ) * ha
  rw [div_eq_iff h2] at h3
  have h4 : a = k * 2 ^ a.natAbs := by exact_mod_cast h3
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply ha0
    simpa using h4
  have h5 : a.natAbs = k.natAbs * 2 ^ a.natAbs := by
    have := congrArg Int.natAbs h4
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have h6 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
  have h7 : a.natAbs < 2 ^ a.natAbs := a.natAbs.lt_two_pow_self
  nlinarith [Nat.zero_le (2 ^ a.natAbs)]
