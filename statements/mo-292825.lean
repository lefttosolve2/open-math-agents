import Mathlib

/-!
# Divisor function of highly composite sets
For a set `S` of integers let `σ₀(S) = |⋃_{x ∈ S} D(x)|`, where `D(x)` is the set of divisors of
`x`, and let `HCS(n, k) = max_{S ⊆ [n], |S| ≤ k} σ₀(S)`. The question records the fact
that `HCS(n, k) = n` iff `k ≥ ⌈n / 2⌉`. This file formalizes exactly that fact, for every
`n ≥ 1` and every `k`, with `HCS(n, k)` written as the supremum over the finite family of all
subsets `S ⊆ {1, ..., n}` with `|S| ≤ k`, and `⌈n / 2⌉` written as `(n + 1) / 2`. The asymptotic
questions about `HCS(n, k)` for constant `k` are not formalized.

Source: https://mathoverflow.net/questions/292825

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_292825

theorem main :
    ∀ n k : ℕ, 1 ≤ n →
      ((((Finset.Icc 1 n).powerset.filter (fun S => S.card ≤ k)).sup
          (fun S => (S.biUnion Nat.divisors).card)) = n ↔ (n + 1) / 2 ≤ k) := by sorry

end OMA.S_mo_292825
