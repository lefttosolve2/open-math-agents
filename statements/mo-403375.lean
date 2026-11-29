import Mathlib

/-!
# Is 2^n +- n ever a triangular number for n > 2? (finite range)

The question notes 2^1 - 1 = T(1), 2^1 + 1 = T(2), 2^2 + 2 = T(3), where T(k) = k(k+1)/2, and
asks whether some n > 2 makes 2^n - n or 2^n + n triangular. The full question is open. This file
formalizes only a finite check: for every n with 3 <= n <= 300, neither 2^n - n nor 2^n + n is
a triangular number (natural-number subtraction is harmless here since 2^n > n).

Source: https://mathoverflow.net/questions/403375
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_403375

theorem main : ∀ n : ℕ, 3 ≤ n → n ≤ 300 →
    ¬ (∃ k : ℕ, 2 ^ n - n = k * (k + 1) / 2) ∧ ¬ (∃ k : ℕ, 2 ^ n + n = k * (k + 1) / 2) := by sorry

end OMA.S_mo_403375
