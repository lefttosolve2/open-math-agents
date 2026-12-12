import OMAStatements.S_mse_1254189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1254189.main := by
  rintro ⟨e⟩
  have h1 : (QuotientAddGroup.mk (1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    have hk' : (k : ℚ) = 1 / 2 := by simpa using hk
    have h3 : (2 * k : ℤ) = 1 := by
      have : (2 * (k : ℚ)) = 1 := by linarith
      exact_mod_cast this
    omega
  have h2 : (2 : ℕ) • (QuotientAddGroup.mk (1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by norm_num⟩
  have h3 := congrArg e h2
  rw [map_nsmul, map_zero] at h3
  have h4 : e (QuotientAddGroup.mk (1 / 2 : ℚ)) = 0 := by simpa using h3
  exact h1 (e.map_eq_zero_iff.mp h4)
