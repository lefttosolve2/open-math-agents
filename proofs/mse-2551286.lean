import OMAStatements.S_mse_2551286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2551286.main := by
  rintro K _ ⟨x, y, z, hxy, hxz, hyz⟩ h
  obtain ⟨d, hd, hd1⟩ : ∃ d : K, d ≠ 0 ∧ 1 + d ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have q : ∀ w : K, w * (1 + w) = 0 := by
      intro w
      rcases eq_or_ne w 0 with hw | hw
      · rw [hw, zero_mul]
      · rw [hcon w hw, mul_zero]
    have e1 : (x - y) * (x + y + 1) = 0 := by linear_combination q x - q y
    have e2 : (x - z) * (x + z + 1) = 0 := by linear_combination q x - q z
    have f1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
    have f2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
    exact hyz (by linear_combination f1 - f2)
  have h1 := h 1 1 0 d one_ne_zero hd hd1
  simp only [div_one, zero_div, add_zero] at h1
  rw [eq_div_iff hd1, one_mul] at h1
  exact hd (by linear_combination h1)
