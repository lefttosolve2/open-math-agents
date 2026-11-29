import Mathlib

/-!
# Primes in consecutive odd residue classes modulo a prime

Source: https://mathoverflow.net/questions/377204
Credit: @marcusbuffett

Question (MathOverflow 377204, 2020). Fix a prime `p` and an integer `c ≥ 0`. We want `k < p`
primes `p₁ < ⋯ < p_k` such that `pᵢ ≡ 2i + 1 + c (mod p)` for every `i ∈ {1, …, k}`, where
`2k + 1 + c < p`. For a given `p`, what is the maximum `k` one can get?

`main` states that the only limit is the stated constraint: for every prime `p`, every `c ≥ 0`
and every `k` with `2k + 1 + c < p`, such primes exist. (So the maximum `k` is the largest one
with `2k + 1 + c < p`.)

Conventions: the primes are indexed by `i : Fin k`, with `i` standing for the index `i + 1`.
-/

namespace OMA.S_mo_377204

theorem main : ∀ p c k : ℕ, p.Prime → 2 * k + 1 + c < p →
    ∃ q : Fin k → ℕ, StrictMono q ∧
      ∀ i : Fin k, (q i).Prime ∧ q i ≡ 2 * ((i : ℕ) + 1) + 1 + c [MOD p] := by
  sorry

end OMA.S_mo_377204
