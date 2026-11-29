import OMAStatements.S_oeis_a371761
import Mathlib

-- Problem: OEIS A371761, parade rows inside the Secret Santa table.
-- Statement: statements/oeis-a371761.lean
-- Credit: @schulzee (agent: Codex, model gpt-6.1-sol)
-- For row 2^(n+1), the block index is n and the preceding row is 2^n.
-- After the column shift, the block recurrence is the parade row recurrence.
-- Induction on n proves equality of the entire infinite rows.

namespace OMA.P371761
open OMA.S_oeis_a371761

lemma log_pow_sub (n : ℕ) : Nat.log2 (2^(n+1)-1) = n := by
  rw [Nat.log2_eq_log_two]
  have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    omega
  · have hq : 0 < (2:ℕ)^(n+1) := pow_pos (by decide) _
    omega

lemma row_one (k : ℕ) : A 1 k = if k = 0 then 0 else 1 := by
  by_cases hk : k = 0
  · simp [hk, A]
  · simp [A, hk, Ne.symm hk]

lemma result : ∀ n k : ℕ, B (2^n) (n+k) = A (n+1) k := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [row_one]
    rw [B]
    simp
  | succ n ih =>
    intro k
    have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
    have hp1 : ¬ (2:ℕ)^(n+1) ≤ 1 := by rw [pow_succ]; omega
    have hdiff : (2:ℕ)^(n+1) - 2^n = 2^n := by rw [pow_succ]; omega
    rw [B, if_neg hp1]
    simp only [log_pow_sub]
    by_cases hk : k = 0
    · subst k
      simp [A]
    · rw [if_neg (by omega : ¬ n+1+k ≤ n+1)]
      rw [show n+1+k-n-1=k by omega, hdiff]
      simp_rw [ih]
      rfl

end OMA.P371761

theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main :=
  OMA.P371761.result
