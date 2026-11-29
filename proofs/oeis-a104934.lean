import OMAStatements.S_oeis_a104934

/-!
# Proof of OEIS A104934 Conjecture

Proves the identity from the FORMULA section of OEIS A104934:
with A007483(-1) = 1, `2 * a n = b n + c (n - 1)` for all `n : ℕ`.
All three sequences satisfy the same linear recurrence `u (n + 2) = 3 * u (n + 1) + 2 * u n`,
so the identity follows by two-step induction on `n`.
-/

open OMA.S_oeis_a104934

private theorem main_succ : ∀ m : ℕ, 2 * a (m + 1) = b (m + 1) + c m
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have h1 := main_succ (k + 1)
    have h0 := main_succ k
    rw [a, b, c]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a104934.main := by
  refine ⟨rfl, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ m => exact main_succ m
