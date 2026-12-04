import Mathlib

/-!
# Finite predictions on an infinite sample space

Source <https://mathoverflow.net/questions/478719>

The hidden distribution is a finitely supported probability mass function on
a type of cardinality \(\aleph_k\). The training data are an ordered \(n\)-tuple
and the last of \(n+1\) independent draws is the test point. A deterministic
strategy assigns a finite set to the training tuple and wins when it contains
the test point. The product of point masses is the probability of the full tuple.

The set in the conclusion consists of success probabilities that a single
strategy can guarantee against every hidden distribution. The question proposes
the supremum \(\max(0,(n-k)/(n+1))\), expressed with natural subtraction before
the cast. This also covers zero training samples.
-/

namespace OMA.S_mo_478719

open scoped BigOperators ENNReal

universe u

open scoped Classical in
noncomputable def winProbability {X : Type u} {n : ℕ}
    (predict : (Fin n → X) → Finset X) (p : PMF X) : ℝ≥0∞ :=
  ∑' sample : Fin (n + 1) → X,
    if sample (Fin.last n) ∈ predict (fun i => sample i.castSucc) then
      ∏ i : Fin (n + 1), p (sample i)
    else 0

theorem main :
    ∀ (k n : ℕ) (X : Type u), Cardinal.mk X = Cardinal.aleph (k : Ordinal.{u}) →
      IsLUB
        {q : ℝ≥0∞ | q ≤ 1 ∧ ∃ predict : (Fin n → X) → Finset X,
          ∀ p : PMF X, p.support.Finite → q ≤ winProbability predict p}
        ((↑(n - k) : ℝ≥0∞) / (↑n + 1)) := by
  sorry

end OMA.S_mo_478719
