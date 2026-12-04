import OMAReductions.R_Green64_green_64_variants_p_sub_one_R2
import Mathlib
-- Step Green64.green_64.variants.p_sub_one.R2.H2: hypothesis H2 of reduction Green64.green_64.variants.p_sub_one.R2
-- Credit: @ehsanmok
-- (2m + 1) - 1 = 2m and Omega is completely additive on nonzero arguments, so Omega(2m) = 1 + Omega(m), which is
-- odd when Omega(m) is even.

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R2.H2 := by
  intro m hm he
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  rw [show 2 * m + 1 - 1 = 2 * m by omega, cardFactors_mul (by norm_num) hm0,
    cardFactors_apply_prime Nat.prime_two]
  rcases he with ⟨k, hk⟩
  exact ⟨k, by omega⟩
