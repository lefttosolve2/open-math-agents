import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a030052

/-- A030052: the first positive base representable by distinct smaller powers. -/
noncomputable def firstRepresentation (n : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ ∃ s : Finset ℕ,
    (∀ k ∈ s, 0 < k ∧ k < m) ∧ m ^ n = ∑ k ∈ s, k ^ n}

/-- A332101: the first positive base whose power is at most the sum of all smaller powers. -/
noncomputable def firstBelowSum (n : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ^ n ≤ ∑ k ∈ Finset.Ico 1 m, k ^ n}

/-- A078607: the first positive base satisfying the indicated strict inequality. -/
noncomputable def firstDoubling (n : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ (m + 1) ^ n < 2 * m ^ n}

theorem main : ∀ n : ℕ, 0 < n →
    firstRepresentation n ≥ firstBelowSum n ∧ firstBelowSum n = firstDoubling n + 2 := by
  sorry

end OMA.S_oeis_a030052
