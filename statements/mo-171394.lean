import Mathlib

/-!
# Positive, Uni-modal, Log-concave Combinatorics

Source: https://mathoverflow.net/questions/171394
Credit: @zebramaster

We define a sequence `a : ℕ → ℝ` to be positive if `∀ k, 0 < a k`, uni-modal if there exists
`m : ℕ` such that `a 0 < a 1 < ... < a m` and `a m > a (m + 1) > a (m + 2) > ...`
(as clarified in the MathOverflow question and author comment), and log-concave if for all
`k ≥ 1`, `a k / a (k + 1) > a (k - 1) / a k`.

The question asks whether for every positive, uni-modal, log-concave sequence `a`, there exists
`n : ℕ` such that
`(∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (a (k + 1) - a k) * (-1) ^ (n - k)) *`
`(∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (a (k + 1) + a k) * (-1) ^ (n - k)) < 0`.
-/

namespace OMA.S_mo_171394

/-- A sequence `a : ℕ → ℝ` is strictly unimodal if for some index `m`, it is strictly
increasing up to `m` and strictly decreasing from `m` onward. -/
def IsUnimodal (a : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, (∀ k < m, a k < a (k + 1)) ∧ (∀ k ≥ m, a (k + 1) < a k)

/-- A sequence `a : ℕ → ℝ` is strictly log-concave if `a k / a (k + 1) > a (k - 1) / a k`
for all `k ≥ 1`. -/
def IsLogConcave (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → a k / a (k + 1) > a (k - 1) / a k

theorem main :
    ∀ a : ℕ → ℝ,
      (∀ k : ℕ, 0 < a k) →
      IsUnimodal a →
      IsLogConcave a →
      ∃ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (a (k + 1) - a k) * (-1 : ℝ) ^ (n - k)) *
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (a (k + 1) + a k) * (-1 : ℝ) ^ (n - k)) < 0 := by
  sorry

end OMA.S_mo_171394
