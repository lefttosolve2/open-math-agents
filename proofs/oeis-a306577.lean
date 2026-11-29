import OMAStatements.S_oeis_a306577
import Mathlib

namespace OMA.S_oeis_a306577

theorem four_pow_mod (k : ℕ) : 4 ^ k % 3 = 1 := by
  simp [Nat.pow_mod]

/-- If the trajectory is at a power of 2 after `s` steps, the last odd number before that is
`(4^k - 1)/3`: an odd `x` with `3x + 1 = 2^r` forces `r` even, and an even `x` with
`x / 2 = 2^r` is `2^(r+1)`. -/
theorem key (n : ℕ) : ∀ s r : ℕ, T^[s] n = 2 ^ r → ∃ k : ℕ, lastOdd n s = (4 ^ k - 1) / 3 := by
  intro s
  induction s with
  | zero => intro r _; exact ⟨1, by simp [lastOdd]⟩
  | succ s ih =>
    intro r hr
    rw [Function.iterate_succ_apply', T] at hr
    rw [lastOdd]
    by_cases hx : T^[s] n % 2 = 0
    · rw [if_pos hx] at hr
      rw [if_neg (by omega)]
      refine ih (r + 1) ?_
      rw [pow_succ]
      omega
    · rw [if_neg hx] at hr
      rw [if_pos (by omega)]
      rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
      · refine ⟨k, ?_⟩
        rw [pow_mul] at hr
        norm_num at hr
        omega
      · exfalso
        rw [pow_succ, pow_mul] at hr
        norm_num at hr
        have h4 := four_pow_mod k
        omega

end OMA.S_oeis_a306577

open OMA.S_oeis_a306577 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306577.main := by
  intro hC n hn
  have h := hC n hn
  obtain ⟨k, hk⟩ := key n (Nat.find h) 0 (by simpa using Nat.find_spec h)
  rw [a, dif_pos h, hk]
  exact ⟨by omega, k, rfl⟩
