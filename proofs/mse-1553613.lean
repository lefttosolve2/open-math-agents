import OMAStatements.S_mse_1553613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1553613.main := by
  intro a b h
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, u - v, by linear_combination huv⟩
