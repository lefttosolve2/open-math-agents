import OMAStatements.S_mse_1566111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1566111.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _
      rw [Nat.cast_zero, Ideal.span_singleton_eq_bot.mpr rfl]
      exact Ideal.bot_prime
  · rw [Ideal.span_singleton_prime (by exact_mod_cast hn.ne'), ← Nat.prime_iff_prime_int]
    constructor
    · intro h
      exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h
