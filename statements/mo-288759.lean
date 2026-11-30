import Mathlib

/-!
# Multiplicative function with f(p) = p + k and few non-squarefree square values

Source: https://mathoverflow.net/questions/288759
-- Credit: @max-otc

The question asks for which odd positive integers `k` (the title takes `k > 1`) there is a
multiplicative `f : ℕ → ℕ` such that `f(p) = p + k` for all large enough odd primes `p`, and
the set `{n : n is not squarefree and f(n) is a perfect square}` is finite. It then asks
whether at least one such `k` exists. This file states that existence claim.

Conventions: `n` ranges over positive integers. Multiplicative means `f 1 = 1` and
`f (m * n) = f m * f n` for coprime positive `m, n`. "Large enough odd prime" means there is
`N` such that the identity holds for every odd prime `p ≥ N`. Following the title, `k > 1`.
-/

namespace OMA.S_mo_288759

theorem main :
    ∃ k : ℕ, Odd k ∧ 1 < k ∧
      ∃ f : ℕ → ℕ,
        f 1 = 1 ∧
        (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n) ∧
        (∃ N : ℕ, ∀ p : ℕ, p.Prime → Odd p → N ≤ p → f p = p + k) ∧
        {n : ℕ | 0 < n ∧ ¬ Squarefree n ∧ IsSquare (f n)}.Finite := by
  sorry

end OMA.S_mo_288759
