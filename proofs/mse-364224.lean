import OMAStatements.S_mse_364224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_364224.main := by
  refine ⟨fun e => ?_⟩
  have hx : (QuotientAddGroup.mk (1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul, mul_one] at hk
    have hk2 : ((k * 2 : ℤ) : ℚ) = 1 := by
      push_cast
      rw [hk]
      norm_num
    have hk3 : k * 2 = 1 := by exact_mod_cast hk2
    omega
  have h2x : (2 : ℕ) • (QuotientAddGroup.mk (1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num]
    exact AddSubgroup.mem_zmultiples 1
  have h3 : (2 : ℕ) • e (QuotientAddGroup.mk (1 / 2 : ℚ)) = 0 := by
    rw [← map_nsmul, h2x, map_zero]
  have hq : e (QuotientAddGroup.mk (1 / 2 : ℚ)) = 0 := by
    rw [nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  exact hx (e.injective (by rw [hq, map_zero]))
