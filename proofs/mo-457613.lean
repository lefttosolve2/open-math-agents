import OMAStatements.S_mo_457613
import Mathlib

/-!
The table is checked by `decide`. For the closed forms, induct on `n` with `γ(0, n) = 1` added:
`γ(H, n+1)` for `H ≤ 7` only involves `γ(K, n)` with `K ≤ 7`, and each step is a polynomial identity.
-/

open OMA.S_mo_457613

private lemma tab : ∀ n ≤ 5, ∀ H ≤ 8, gamma H n = (table.getD n []).getD H 0 := by decide

private lemma allf : ∀ n : ℕ, (gamma 0 n : ℚ) = 1 ∧ (gamma 1 n : ℚ) = 1 ∧
      (gamma 2 n : ℚ) = (n : ℚ) ∧
      (gamma 3 n : ℚ) = ((n : ℚ) - 1) * n / 2 ∧
      (gamma 4 n : ℚ) = ((n : ℚ) - 1) ^ 2 * n / 2 ∧
      (gamma 5 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) ^ 2 * n / 4 ∧
      (gamma 6 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (8 * (n : ℚ) ^ 2 - 21 * n + 11) / 40 ∧
      (gamma 7 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (14 * (n : ℚ) ^ 3 - 69 * (n : ℚ) ^ 2 + 100 * n - 37) / 120 := by
  intro n
  induction n with
  | zero => simp [gamma]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    simp only [gamma, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_zero, zero_add, Nat.reduceDiv, Nat.reduceSub, Nat.cast_one]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  refine ⟨tab, fun n => ?_⟩
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := allf n
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
