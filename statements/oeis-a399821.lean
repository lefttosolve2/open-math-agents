import Mathlib

/-!
# A399821: Maximum number of elements in an admissible tuple with consecutive gaps at most 2n.

Source: https://oeis.org/A399821
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a399821

private def admissibleTuple (n : ℕ) {m : ℕ} (t : Fin (m + 1) → ℕ) : Prop :=
  StrictMono t ∧
    (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2 * n) ∧
    ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r

private def span {m : ℕ} (t : Fin (m + 1) → ℕ) : ℕ :=
  t (Fin.last m) - t 0

/-- For every gap parameter `n`, arbitrarily far out in the primes there is a
cluster of consecutive primes with gaps at most `2n` whose cardinality equals
the maximum cardinality of an admissible tuple with that gap bound. -/
theorem main :
    ∀ n : ℕ, ∃ M : ℕ,
      (∀ (m : ℕ) (t : Fin (m + 1) → ℕ), admissibleTuple n t → m + 1 ≤ M) ∧
      ∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m + 1) → ℕ),
        B < p ∧ t 0 = 0 ∧ admissibleTuple n t ∧ m + 1 = M ∧
        ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p + span t) ↔ ∃ i, q = p + t i := by
  sorry

end OMA.S_oeis_a399821
