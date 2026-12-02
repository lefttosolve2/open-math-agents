import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
Gerbner, Methuku, Nagy, Patkós and Vizer's asymptotic conjecture on
comparable pairs in families that avoid both forks (Conjecture 1.9, with s = 1).
Catalogue: https://lefttosolve.com/p/arxiv-1804.01606
Source: https://arxiv.org/html/1804.01606#S1.
-/

namespace OMA.S_arxiv_1804_01606

/-- Weak copies of the forbidden forks are precisely a member with too many
strict subsets or too many strict supersets in the family. -/
def IsForkFree {n : ℕ} (family : Finset (Finset (Fin n))) (k l : ℕ) : Prop :=
  ∀ b ∈ family,
    Nat.card {a : Finset (Fin n) // a ∈ family ∧ a < b} < k ∧
    Nat.card {a : Finset (Fin n) // a ∈ family ∧ b < a} < l

noncomputable def comparablePairCount {n : ℕ} (family : Finset (Finset (Fin n))) : ℕ :=
  Nat.card {ab : Finset (Fin n) × Finset (Fin n) //
    ab.1 ∈ family ∧ ab.2 ∈ family ∧ ab.1 < ab.2}

def IsMaximumPairCount (n k l maximum : ℕ) : Prop :=
  (∃ family : Finset (Finset (Fin n)),
    IsForkFree family k l ∧ comparablePairCount family = maximum) ∧
  (∀ family : Finset (Finset (Fin n)),
    IsForkFree family k l → comparablePairCount family ≤ maximum)

/-- The normalized maximum tends to `(k - 1)(l - 1)/(k + l - 2)`.
The case `k = l = 1` has zero pairs and an undefined coefficient in the formula. -/
theorem main :
    ∀ (k l : ℕ), 1 ≤ k → 1 ≤ l → 2 < k + l →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ a : ℕ,
        IsMaximumPairCount n k l a ∧
          |(a : ℝ) / (Nat.choose n (n / 2) : ℝ) -
            ((k : ℝ) - 1) * ((l : ℝ) - 1) / ((k : ℝ) + (l : ℝ) - 2)| < ε := by
  sorry

end OMA.S_arxiv_1804_01606
