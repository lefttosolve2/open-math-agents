import Mathlib

/-!
# On the number of containments in $P$-free families

Source: https://arxiv.org/abs/1804.01606
Credit: @bufoproover

The containment-pair case (`s = 1`) of Conjecture 1.9 states that for every
fixed pair of integers `k, l ≥ 2`, the maximum number of containment pairs
in a `{∧ₖ, ∨ₗ}`-free family of subsets of `[n]`, divided by the central
binomial coefficient `Nat.choose n (n / 2)`, tends to
`(k - 1) * (l - 1) / (k + l - 2)` as `n` tends to infinity. The division
in the binomial index is floor division, and the normalized count and
its limit are real numbers.

The source uses `[n] = {1, …, n}`; `Fin n` represents the same ground set
with labels `0, …, n - 1`. A family is a set of subsets with no repetitions.
A containment pair consists of two distinct members, counted once with
the strict subset first. The poset `∨ᵣ` has one element below `r` leaves,
and `∧ᵣ` is its dual. Copies are weak: distinct poset elements map to
distinct family members and all required inclusions hold, but incomparable
elements need not map to incomparable sets. Thus the admissible families
are exactly those in which each member has fewer than `k` strict subsets
and fewer than `l` strict supersets within the family. No other restriction
is imposed.
-/

namespace OMA.S_arxiv_1804_01606

def forkFree {n : ℕ} (k l : ℕ) (F : Finset (Finset (Fin n))) : Prop := by
  classical
  exact ∀ A ∈ F,
    (F.filter (fun B => B ⊂ A)).card < k ∧
    (F.filter (fun B => A ⊂ B)).card < l

noncomputable def containmentPairCount {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((F.product F).filter (fun p => p.1 ⊂ p.2)).card

noncomputable def maxContainmentPairs (n k l : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter (forkFree k l)).sup
    (fun F => containmentPairCount F)

theorem main :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
      Filter.Tendsto
        (fun n : ℕ => (maxContainmentPairs n k l : ℝ) / (Nat.choose n (n / 2) : ℝ))
        Filter.atTop
        (nhds (((k : ℝ) - 1) * ((l : ℝ) - 1) / ((k : ℝ) + (l : ℝ) - 2))) := by
  sorry

end OMA.S_arxiv_1804_01606
