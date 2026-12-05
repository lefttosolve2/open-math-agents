import OMAStatements.S_mse_3332081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3332081.main := by
  intro n hn hnp k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have := Nat.factorial_pos (n - 1)
    rw [pow_zero] at hk
    omega
  · apply hnp
    rw [Nat.prime_iff_fac_equiv_neg_one (by omega)]
    have h1 : ((Nat.factorial (n - 1) + 1 : ℕ) : ZMod n) = 0 := by
      rw [hk]
      push_cast
      rw [ZMod.natCast_self, zero_pow hk0.ne']
    push_cast at h1
    linear_combination h1
