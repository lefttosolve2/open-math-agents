import Mathlib

/-!
# Upper bound on top-k selection bias

Douglas Zare, MathOverflow 65706, the finite-sample upper bound.
https://mathoverflow.net/a/65831

Selecting by the noisy scores incurs at most the average error obtained
by selecting the largest errors themselves. If the true rates are constant,
selection by the noisy scores attains that bound. The inequality holds
for each realization of the errors.
-/

open scoped BigOperators

namespace OMA.S_mo_65706

def TopK {n : ℕ} (k : ℕ) (s : Finset (Fin n)) (score : Fin n → ℝ) : Prop :=
  s.card = k ∧ ∀ i ∈ s, ∀ j ∉ s, score j ≤ score i

theorem main : ∀ (n k : ℕ), 0 < k →
    ∀ (p e : Fin n → ℝ) (selected largestErrors : Finset (Fin n)),
    TopK k selected (fun i => p i + e i) →
    TopK k largestErrors e →
    let bias := (∑ i ∈ selected, ((p i + e i) - p i)) / (k : ℝ)
    let upper := (∑ i ∈ largestErrors, e i) / (k : ℝ)
    bias ≤ upper ∧ ((∀ i j, p i = p j) → bias = upper) := by
  sorry

end OMA.S_mo_65706
