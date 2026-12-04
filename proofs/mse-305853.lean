import OMAStatements.S_mse_305853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_305853.main := by
  intro m k hkm
  have hd : ∀ n : ℕ, k ≤ n → ∏ i ∈ Finset.range k, ((n : ℚ) - i) = (n.descFactorial k : ℚ) := by
    intro n hn
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]
  rw [Finset.prod_div_distrib, hd m hkm, hd k le_rfl, Nat.descFactorial_self]
  have h0 : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← Nat.factorial_mul_descFactorial hkm, Nat.cast_mul, mul_comm (k.factorial : ℚ), mul_div_mul_left _ _ h0]
