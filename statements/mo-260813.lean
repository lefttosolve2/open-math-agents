import Mathlib

/-!
# MathOverflow 260813: simultaneous small remainders and excluded linear relations

Source: https://mathoverflow.net/questions/260813
-- Credit: @max-otc

The asker (user94040) asks: "Is it always true that if for a given sequence we can exclude a
linear relation with coefficients `< n^δ` then we can always achieve `r = 1 - δ` for that
sequence?" Here `r` is the exponent in the target box: some multiplier `p` should send every
`c_i` to a residue in `[0, q^r]`. The answer by Jan-Christoph Schlage-Puchta says this is not
always true.

Reading: the modulus is a prime `q`, and `c_0, ..., c_k` are natural numbers (`k ≥ 1`).
"Excluding a linear relation with coefficients `< q^δ`" means that for every nonzero integer
vector `α` with `|α_i| < q^δ` for all `i`, `q` does not divide `∑ α_i c_i`.
"Achieving `r = 1 - δ`" means there is a multiplier `m` with `0 < m < q` such that
`m * c_i mod q ≤ q^(1-δ)` for every `i`. The multiplier is required to be nonzero, since
`m = 0` would make the claim trivial. `δ` ranges over `(0, 1)`.
-/

namespace OMA.S_mo_260813

theorem main :
    ∀ (k : ℕ), 1 ≤ k → ∀ (q : ℕ), q.Prime → ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (c : Fin (k + 1) → ℕ),
      (∀ α : Fin (k + 1) → ℤ, α ≠ 0 →
          (∀ i, |(α i : ℝ)| < (q : ℝ) ^ δ) →
          ¬ ((q : ℤ) ∣ ∑ i, α i * (c i : ℤ))) →
      ∃ m : ℕ, 0 < m ∧ m < q ∧
        ∀ i, (((m * c i) % q : ℕ) : ℝ) ≤ (q : ℝ) ^ (1 - δ) := by
  sorry

end OMA.S_mo_260813
