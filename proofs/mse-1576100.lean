import OMAStatements.S_mse_1576100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1576100.main := by
  intro a b c hab hc
  rw [← Int.isCoprime_iff_gcd_eq_one] at hab
  obtain ⟨u, v, huv⟩ := hab
  obtain ⟨k, hk⟩ := hc
  refine ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨u - v, v * k, ?_⟩, Int.isCoprime_iff_gcd_eq_one.mp ⟨v - u, u * k, ?_⟩⟩
  · linear_combination huv - v * hk
  · linear_combination huv - u * hk
