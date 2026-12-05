import OMAStatements.S_mse_1325078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1325078.main := by
  intro a b c hd h
  rw [← Int.isCoprime_iff_gcd_eq_one] at h
  rw [← Int.isCoprime_iff_gcd_eq_one, ← Int.isCoprime_iff_gcd_eq_one]
  have h1 : IsCoprime (b + c) b := by
    have := h.symm.add_mul_left_left 1
    rwa [mul_one, add_comm] at this
  have h2 : IsCoprime (b + c) c := by
    have := h.add_mul_left_left 1
    rwa [mul_one] at this
  exact ⟨h1.of_isCoprime_of_dvd_left hd, h2.of_isCoprime_of_dvd_left hd⟩
